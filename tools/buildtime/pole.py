#!/usr/bin/env python3
# Copyright (c) 2026 Claude. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Claude
"""Measure module build times and find the build's longest pole.

The *longest pole* (Mathlib's `lake exe pole`) is the import chain whose summed elaboration time
is largest: however many cores a build has, it cannot finish sooner. Mathlib weights it with
per-file timings from its speed centre; this library has none, so this tool measures them with
`lake lean` against an up-to-date build (restore caches first with `scripts/cache/ensure.sh`).

  pole.py sample  [--n 240] [--jobs 4]   time a random sample; fits seconds per source line
  pole.py refine  [--jobs 2] [--rounds 12]
                                         time the estimated pole until every module on it is measured
  pole.py report  [--commits 2400]       pole, total work, simulated build time per core count,
                                         and per-commit rebuild cost on first-parent history

Measurements append to `tools/buildtime/_data/timings.jsonl` (ignored by Git). Unmeasured
modules are estimated from the sample's linear fit on non-blank lines. Each `lake lean` call
includes roughly `LAKE_OVERHEAD` seconds of Lake start-up that a real build pays once, which the
report subtracts.
"""

from __future__ import annotations

import argparse
import heapq
import json
import os
import random
import re
import statistics as st
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = Path(__file__).resolve().parent / "_data"
TIMINGS = DATA / "timings.jsonl"
LAKE_OVERHEAD = 0.7
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.']+)", re.M)


def load_graph() -> tuple[dict[str, set[str]], dict[str, int]]:
    """Library module -> imported library modules, and non-blank line counts."""
    g: dict[str, set[str]] = {}
    loc: dict[str, int] = {}
    for p in (ROOT / "CslibFrontier").rglob("*.lean"):
        m = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        text = p.read_text(errors="replace")
        g[m] = set(IMPORT.findall(text[:30000]))
        loc[m] = sum(1 for line in text.splitlines() if line.strip())
    return {m: {i for i in deps if i in g} for m, deps in g.items()}, loc


def topo(g: dict[str, set[str]]) -> list[str]:
    order: list[str] = []
    seen: set[str] = set()
    for root in g:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(g[root]))]
        while stack:
            node, it = stack[-1]
            for d in it:
                if d not in seen:
                    seen.add(d)
                    stack.append((d, iter(g[d])))
                    break
            else:
                stack.pop()
                order.append(node)
    return order


def pole(g, w) -> tuple[float, list[str]]:
    best: dict[str, float] = {}
    prev: dict[str, str | None] = {}
    for m in topo(g):
        d = max(g[m], key=best.__getitem__, default=None)
        best[m] = w[m] + (best[d] if d else 0.0)
        prev[m] = d
    end = max(best, key=best.__getitem__)
    chain = [end]
    while prev[chain[-1]]:
        chain.append(prev[chain[-1]])
    return best[end], chain[::-1]


def measurements() -> dict[str, dict]:
    out: dict[str, dict] = {}
    if TIMINGS.exists():
        for line in TIMINGS.read_text().splitlines():
            r = json.loads(line)
            # Keep the least contended measurement of each module.
            if r["ok"] and (r["module"] not in out or r["jobs"] < out[r["module"]]["jobs"]):
                out[r["module"]] = r
    return out


def fit(meas, loc, key) -> tuple[float, float]:
    """Least-squares `a + b * lines` for `key` over the random sample."""
    rs = [r for r in meas.values() if r.get("sample")]
    if len(rs) < 20:
        sys.exit("run `pole.py sample` first")
    xs = [loc[r["module"]] for r in rs]
    ys = [r[key] for r in rs]
    mx, my = st.mean(xs), st.mean(ys)
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return my - b * mx, b


def weights(g, loc, meas, key) -> dict[str, float]:
    a, b = fit(meas, loc, key)
    return {m: max(0.3, (meas[m][key] if m in meas else a + b * loc[m]) - LAKE_OVERHEAD) for m in g}


def time_modules(mods: list[str], jobs: int, sample: bool) -> None:
    DATA.mkdir(exist_ok=True)
    done = set(measurements())
    mods = [m for m in mods if m not in done]

    def run(m: str) -> dict:
        t0 = time.monotonic()
        p = subprocess.Popen(["lake", "lean", m.replace(".", "/") + ".lean"], cwd=ROOT,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        _, status, ru = os.wait4(p.pid, 0)
        return {"module": m, "wall": round(time.monotonic() - t0, 3),
                "cpu": round(ru.ru_utime + ru.ru_stime, 3), "rss_kb": ru.ru_maxrss,
                "ok": status == 0, "jobs": jobs, "sample": sample}

    with ThreadPoolExecutor(jobs) as ex, TIMINGS.open("a") as f:
        for i, r in enumerate(ex.map(run, mods), 1):
            f.write(json.dumps(r) + "\n")
            f.flush()
            print(f"[{i}/{len(mods)}] {r['wall']:6.1f}s {r['module']}", flush=True)


def simulate(g, w, cores: int) -> float:
    """Greedy list scheduling, as Lake starts any ready module when a core frees up."""
    indeg = {m: len(d) for m, d in g.items()}
    users: dict[str, list[str]] = {m: [] for m in g}
    for m, ds in g.items():
        for d in ds:
            users[d].append(m)
    ready = sorted(m for m in g if not indeg[m])
    running: list[tuple[float, str]] = []
    t, free = 0.0, cores
    while ready or running:
        while ready and free:
            m = ready.pop()
            heapq.heappush(running, (t + w[m], m))
            free -= 1
        t, m = heapq.heappop(running)
        free += 1
        for u in users[m]:
            indeg[u] -= 1
            if not indeg[u]:
                ready.append(u)
    return t


def per_commit(g, cpu, wall, n_commits: int) -> list[tuple[str, float, float]]:
    """(commit, downstream CPU work, downstream pole) per first-parent commit.

    Upper bounds: every changed module is assumed to change its public surface, so its whole
    transitive importer cone rebuilds (see `scripts/check_hub_impact.py` for the finer rule).
    """
    log = subprocess.run(["git", "log", "--first-parent", "--name-only", "--format=format:@@%h",
                          "-n", str(n_commits), "HEAD", "--", "CslibFrontier/*.lean"],
                         cwd=ROOT, capture_output=True, text=True, check=True).stdout
    users: dict[str, set[str]] = {m: set() for m in g}
    for m, ds in g.items():
        for d in ds:
            users[d].add(m)
    order = topo(g)
    idx = {m: i for i, m in enumerate(order)}
    up: dict[str, float] = {}
    cone: dict[str, int] = {}
    for m in reversed(order):
        up[m] = wall[m] + max((up[u] for u in users[m]), default=0.0)
        bits = 1 << idx[m]
        for u in users[m]:
            bits |= cone[u]
        cone[m] = bits
    arr = [cpu[m] for m in order]
    rows = []
    for block in log.split("@@")[1:]:
        sha, *paths = [p for p in block.split("\n") if p.strip()]
        mods = [m for m in (p[:-5].replace("/", ".") for p in paths) if m in g]
        if not mods or len(paths) > 150:  # skip renames and sweeping refactors
            continue
        bits = 0
        for m in mods:
            bits |= cone[m]
        work = 0.0
        while bits:
            low = bits & -bits
            work += arr[low.bit_length() - 1]
            bits ^= low
        rows.append((sha, work, max(up[m] for m in mods)))
    return rows


def report(args) -> None:
    g, loc = load_graph()
    meas = measurements()
    cpu, wall = weights(g, loc, meas, "cpu"), weights(g, loc, meas, "wall")
    total = sum(cpu.values())
    length, chain = pole(g, wall)
    a, b = fit(meas, loc, "cpu")
    print(f"{len(g)} modules, {sum(map(len, g.values()))} imports, {len(meas)} measured")
    print(f"CPU per module ~ {a - LAKE_OVERHEAD:.2f}s + {b * 1000:.1f}s per 1000 lines")
    print(f"total work {total / 3600:.1f} CPU-hours; fixed per-module share "
          f"{len(g) * (a - LAKE_OVERHEAD) / total:.0%}")
    unmeasured = sum(m not in meas for m in chain)
    print(f"longest pole {length:.0f}s over {len(chain)} modules ({unmeasured} unmeasured); "
          f"available parallelism {total / length:.0f}x")
    for c in (4, 8, 16, 64):
        w = cpu if c <= 16 else wall  # saturated cores leave no room for in-file parallelism
        print(f"  {c:3d} cores: simulated {simulate(g, w, c) / 3600:5.2f} h, "
              f"lower bound {max(total / c, length) / 3600:5.2f} h")
    print("pole (s, cumulative s, module):")
    acc = 0.0
    for m in chain:
        acc += wall[m]
        print(f"  {wall[m]:6.1f} {acc:6.0f}  {m}")
    rows = per_commit(g, cpu, wall, args.commits)
    if rows:
        print(f"per-commit rebuild upper bound over {len(rows)} commits:")
        for c in (4, 8):
            ts = sorted(max(wk / c, p) for _, wk, p in rows)
            big = sum(t for t in ts if t > 1800)
            print(f"  {c} cores: median {st.median(ts) / 60:.1f} min, p90 "
                  f"{ts[int(0.9 * len(ts))] / 60:.1f} min, max {ts[-1] / 60:.0f} min; "
                  f"commits over 30 min carry {big / sum(ts):.0%} of the total; "
                  f"pole-bound {sum(p > wk / c for _, wk, p in rows) / len(rows):.0%}")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("sample")
    s.add_argument("--n", type=int, default=240)
    s.add_argument("--jobs", type=int, default=4)
    s.add_argument("--seed", type=int, default=1)
    r = sub.add_parser("refine")
    r.add_argument("--jobs", type=int, default=2)
    r.add_argument("--rounds", type=int, default=12)
    p = sub.add_parser("report")
    p.add_argument("--commits", type=int, default=2400)
    args = ap.parse_args()
    g, loc = load_graph()
    if args.cmd == "sample":
        random.seed(args.seed)
        time_modules(random.sample(sorted(g), args.n), args.jobs, sample=True)
    elif args.cmd == "refine":
        for _ in range(args.rounds):
            meas = measurements()
            _, chain = pole(g, weights(g, loc, meas, "wall"))
            todo = [m for m in chain if m not in meas]
            print(f"pole has {len(chain)} modules, {len(todo)} unmeasured", flush=True)
            if not todo:
                break
            time_modules(todo, args.jobs, sample=False)
    else:
        report(args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
