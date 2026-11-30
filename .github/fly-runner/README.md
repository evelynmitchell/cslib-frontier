# Lean CI on a Fly Machine

When this is configured, every push to `main` (a merged pull request) and every merge-group run
starts a fresh Fly Machine, registers it as a one-job GitHub Actions runner, and runs the
`lean-checks` job of [Lean Action CI](../workflows/lean_action_ci.yml) on it. Results, logs, caches
and the required `ci-checks` status report to GitHub as with a hosted runner. The Machine exits
after its one job and Fly destroys it, so it is billed per second only while a build runs.

Pull requests never use it. A self-hosted runner in a public repository must not run code from
untrusted branches, so the `fly-runner` job runs only for `push` to `main` and `merge_group`
(`scripts/test_prepare_runner.py` checks this).

## How a run works

1. `fly-runner` (on `ubuntu-latest`) runs [`start.sh`](start.sh). It asks GitHub for a just-in-time
   runner configuration labelled `fly-<run id>-<attempt>`, starts a Machine from
   `registry.fly.io/<app>:latest` with that configuration, and waits until GitHub reports the runner
   online.
2. `lean-checks` runs on that label, in a Debian stable ([`Dockerfile`](Dockerfile)) image. The
   Machine's [entrypoint](entrypoint.sh) puts the runner's
   home (work folder and `~/.elan`) in memory, because a Fly Machine's root filesystem is limited to
   8 GB and a build needs about 30 GB. It runs exactly one job, then exits.
3. `fly-runner-cleanup` deletes the Machine and the runner registration if anything is left, for
   example after a cancelled run.

If the Machine cannot be started or does not come online within five minutes, `start.sh` removes
what it created and `lean-checks` runs on the runner it would otherwise use (`MAIN_BUILD_RUNNER`,
`MERGE_GROUP_RUNNER` or `ubuntu-24.04`). A runner whose job never arrives exits after six hours.

## Set up

1. Create an app to hold the Machines and the image:
   ```sh
   fly apps create <app>
   ```
2. Create a deploy token scoped to that app. It lets the workflows start and delete Machines and
   push the image:
   ```sh
   fly tokens create deploy --app <app>
   ```
   Store it as the repository secret `FLY_API_TOKEN`.
3. Create a fine-grained GitHub personal access token with access to this repository only and the
   repository permission **Administration: Read and write**, which registering self-hosted
   runners requires. Store it as the repository secret `FLY_RUNNER_GITHUB_TOKEN`. Note its expiry:
   when it lapses, builds fall back to hosted runners and `fly-runner` reports the error.
4. Set the repository variable `FLY_RUNNER_APP` to the app name. Optional variables:

   | Variable | Default | |
   |---|---|---|
   | `FLY_RUNNER_CPUS` | `16` | Performance CPUs; 16 is the largest documented Fly size |
   | `FLY_RUNNER_MEMORY_MB` | `131072` | Up to 8 GB per performance CPU. The in-memory work folder takes up to 80 % |
   | `FLY_RUNNER_REGION` | Fly's choice | A region with performance capacity near GitHub, e.g. `iad` |

5. Build and push the image: run the **Fly runner image** workflow from the Actions tab, or locally
   ```sh
   cd .github/fly-runner
   fly deploy --app <app> --config fly.toml --build-only --push --image-label latest
   ```
   The workflow rebuilds it on changes to this directory and monthly.
6. In **Settings → Actions → General**, require approval for workflows from outside contributors.

Delete `FLY_RUNNER_APP` to stop using Fly without a commit.

## Size and cost

At 16 performance CPUs and 128 GB, check [Fly's pricing](https://fly.io/docs/pricing/) for the
current per-second rate. A new Fly organization may need a quota increase for performance CPUs.
If Fly makes a larger size available, raise `FLY_RUNNER_CPUS` and `FLY_RUNNER_MEMORY_MB`.

[`tools/buildtime`](../../tools/buildtime/README.md) estimates about 14.3 CPU-hours for a cold
library build: about 0.9 h on 16 cores and 0.27 h on 64. Most pushes to `main` restore nearly
everything from the remote cache and rebuild only what changed, so they gain less.
