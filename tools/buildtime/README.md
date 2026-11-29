# Build time and the longest pole

`pole.py` measures how long library modules take to elaborate and computes the build's *longest
pole*: the import chain with the largest summed elaboration time. Mathlib uses the same measure
(`lake exe pole`, weighted by per-file timings from its speed centre) to decide which imports to
split. No build here records per-module times (Lake traces hold only hashes, and CI restores
almost everything from the remote cache), so this tool measures them with `lake lean`.

```sh
scripts/cache/ensure.sh && lake build CslibFrontier   # every dependency must be up to date
python3 tools/buildtime/pole.py sample                 # ~10 min on 4 cores: 240 random modules
python3 tools/buildtime/pole.py refine                 # ~15 min: measure the estimated pole
python3 tools/buildtime/pole.py report                 # seconds
```

Timings go to `_data/timings.jsonl`, which Git ignores. Modules that have not been measured are
estimated from a linear fit of the sample on non-blank lines (r ≈ 0.7). `refine` repeats until every
module on the pole has been measured. Measured times include about 0.7 s of Lake start-up per call,
which the report subtracts.

## Findings (29 November 2026, `979cf21b`, 4-core container)

| | |
|---|---|
| Library modules / imports | 11,398 / 44,327 |
| Total elaboration work | ≈ 14.3 CPU-hours |
| Fixed cost per module (loading imports) | ≈ 1.9 s, **43 %** of the total |
| Longest pole | ≈ 507 s over 65 modules, from `Probability.PMF` through the `WordRAM.Succinct*` dictionary chain to `ResizableSuccinct` |
| Available parallelism (work ÷ pole) | ≈ 100× |
| Simulated cold build | 3.6 h on 4 cores, 1.8 h on 8, 0.9 h on 16, 0.27 h on 64 |

* **Scheduling order does not matter on CI hardware.** Simulated greedy (Lake) and critical-path-
  first schedules agree within 1 % up to 16 cores; they first differ, by about 10 %, at 64 cores.
  On the 4- and 8-core runners the build is limited by total work, not by the pole.
* **The pole's edges are real dependencies.** `lake shake` finds no removable import between
  consecutive modules of the pole. Shortening it means restructuring the succinct dictionary
  development, which matters only for 64+ core builds and for edits inside that chain.
* **The fixed per-module cost is the largest single lever on total work.** 3,069 modules have
  fewer than 100 non-blank lines, and each one pays about 1.9 s to load its imports.
* **Incremental rebuilds are dominated by hub edits.** Over the last 2,383 first-parent commits,
  the median commit's downstream rebuild takes under a minute on 4 cores, but the 5 % that rebuild
  for more than 30 minutes account for half of all rebuild time. These are upper bounds, because
  they assume every edit changes the module's public surface (`scripts/check_hub_impact.py`
  models the module system's finer rule).
