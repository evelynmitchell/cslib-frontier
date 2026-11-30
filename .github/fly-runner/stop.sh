#!/usr/bin/env bash
# Destroy a Fly runner Machine and its runner registration if either is left over (README.md).
# A finished one-job runner has already exited and been removed, so 404s are expected.
set -uo pipefail

if [[ -n "${FLY_MACHINE:-}" ]]; then
  curl -sS -o /dev/null -w "Fly Machine ${FLY_MACHINE}: HTTP %{http_code}\n" -X DELETE \
    -H "Authorization: Bearer ${FLY_API_TOKEN}" \
    "https://api.machines.dev/v1/apps/${FLY_APP}/machines/${FLY_MACHINE}?force=true"
fi
if [[ -n "${FLY_RUNNER_ID:-}" ]]; then
  curl -sS -o /dev/null -w "Runner ${FLY_RUNNER_ID}: HTTP %{http_code}\n" -X DELETE \
    -H "Authorization: Bearer ${FLY_RUNNER_GITHUB_TOKEN}" -H "Accept: application/vnd.github+json" \
    "https://api.github.com/repos/${GITHUB_REPOSITORY}/actions/runners/${FLY_RUNNER_ID}"
fi
exit 0
