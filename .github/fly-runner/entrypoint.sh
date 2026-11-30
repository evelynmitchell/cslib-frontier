#!/usr/bin/env bash
# Run one Actions job, then exit so that the Fly Machine stops and destroys itself.
# The root filesystem of a Fly Machine is limited to 8 GB, while `.lake`, the toolchain and the
# cache staging of a build reach about 30 GB, so the runner's home (its work folder and ~/.elan)
# lives in memory.
set -euo pipefail

: "${RUNNER_JITCONFIG:?RUNNER_JITCONFIG is not set}"
home=/home/runner
mount -t tmpfs -o "size=${RUNNER_TMPFS_SIZE:-80%},mode=0755" tmpfs "$home"
cp -a /opt/actions-runner "$home/actions-runner"
chown -R runner:runner "$home"
cd "$home/actions-runner"
# A job that never arrives (a cancelled run) must not keep a large machine alive.
exec timeout --kill-after=60 "${RUNNER_MAX_SECONDS:-21600}" \
  sudo --preserve-env=RUNNER_JITCONFIG -u runner HOME="$home" \
  bash -c 'exec ./run.sh --jitconfig "$RUNNER_JITCONFIG"'
