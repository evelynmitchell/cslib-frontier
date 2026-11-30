#!/usr/bin/env bash
# Register a one-job Actions runner and start it on a new Fly Machine (README.md).
# Writes the `label`, `machine` and `runner` outputs to $GITHUB_OUTPUT. Any failure leaves no runner or
# Machine behind and exits nonzero, so the workflow falls back to a GitHub-hosted runner.
set -euo pipefail

: "${FLY_API_TOKEN:?}" "${FLY_RUNNER_GITHUB_TOKEN:?}" "${FLY_APP:?}"
: "${GITHUB_REPOSITORY:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_RUN_ATTEMPT:?}"
cpus="${FLY_CPUS:-16}"
memory_mb="${FLY_MEMORY_MB:-131072}"
region="${FLY_REGION:-}"
online_timeout="${FLY_ONLINE_TIMEOUT:-300}"
label="fly-${GITHUB_RUN_ID}-${GITHUB_RUN_ATTEMPT}"
machines="https://api.machines.dev/v1/apps/${FLY_APP}/machines"
gh_api="https://api.github.com/repos/${GITHUB_REPOSITORY}/actions/runners"

github() {
  curl -fsS -H "Authorization: Bearer ${FLY_RUNNER_GITHUB_TOKEN}" \
    -H "Accept: application/vnd.github+json" -H "X-GitHub-Api-Version: 2022-11-28" "$@"
}
fly() { curl -fsS -H "Authorization: Bearer ${FLY_API_TOKEN}" -H "Content-Type: application/json" "$@"; }

runner_id=
machine_id=
cleanup() {
  [[ -n "$machine_id" ]] && fly -X DELETE "${machines}/${machine_id}?force=true" >/dev/null || true
  [[ -n "$runner_id" ]] && github -X DELETE "${gh_api}/${runner_id}" >/dev/null || true
}
trap 'echo "::error::Could not start a Fly runner; falling back to a GitHub-hosted runner"; cleanup' ERR

jit="$(github -X POST "${gh_api}/generate-jitconfig" -d "$(jq -n --arg name "$label" \
  '{name: $name, runner_group_id: 1, labels: [$name], work_folder: "_work"}')")"
runner_id="$(jq -r .runner.id <<<"$jit")"
config="$(jq -r .encoded_jit_config <<<"$jit")"
echo "::add-mask::${config}"

request="$(jq -n --arg name "$label" --arg region "$region" --arg app "$FLY_APP" \
  --arg config "$config" --argjson cpus "$cpus" --argjson memory "$memory_mb" '{
    name: $name,
    config: {
      image: "registry.fly.io/\($app):latest",
      guest: {cpu_kind: "performance", cpus: $cpus, memory_mb: $memory},
      env: {RUNNER_JITCONFIG: $config},
      auto_destroy: true,
      restart: {policy: "no"}
    }
  } + (if $region == "" then {} else {region: $region} end)')"
machine_id="$(fly -X POST "$machines" -d "$request" | jq -r .id)"
echo "Started Fly Machine ${machine_id} (${cpus} performance CPUs, ${memory_mb} MB) for ${label}"

# Wait until GitHub sees the runner online, so a Machine that fails to boot falls back instead of
# leaving the build queued.
deadline=$((SECONDS + online_timeout))
until [[ "$(github "${gh_api}/${runner_id}" | jq -r .status)" == online ]]; do
  if ((SECONDS >= deadline)); then
    echo "::error::Runner ${label} was not online after ${online_timeout}s"
    false
  fi
  sleep 5
done
echo "Runner ${label} is online"
trap - ERR
printf 'label=%s\nmachine=%s\nrunner=%s\n' "$label" "$machine_id" "$runner_id" \
  >> "${GITHUB_OUTPUT:-/dev/stdout}"
