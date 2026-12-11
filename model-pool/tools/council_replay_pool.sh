#!/bin/bash
# Usage: tools/council_replay_pool.sh POOL SOURCE_OUTPUT SNAPSHOT OUT_DIR
#
# Replays each record of POOL as a Pi council member against one saved AAR
# council turn (aar council-replay --basis snapshot), one record at a time.
# A record passes when its replay writes result.json with status ok.  A
# record with an OUT_DIR/NN.exit file is not replayed again, so a stopped
# check resumes.  Requires arb/.bin/aar (make -C arb build), podman with the
# agentcourt-pi-sandbox image, jq, and OPENROUTER_API_KEY.  Exits 1 if any
# record fails.
set -euo pipefail

if [ $# -ne 4 ]; then
  echo "usage: $0 POOL SOURCE_OUTPUT SNAPSHOT OUT_DIR" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/../.." && pwd)
aar=$root/arb/.bin/aar
if [ ! -x "$aar" ]; then
  echo "$aar is missing: run make -C arb build" >&2
  exit 2
fi
if [ -z "${OPENROUTER_API_KEY:-}" ]; then
  echo "OPENROUTER_API_KEY is not set" >&2
  exit 2
fi
pool=$(realpath "$1")
src=$(realpath "$2")
snap=$(realpath "$3")
mkdir -p "$4/configs"
out=$(realpath "$4")

failed=()
n=0
while IFS= read -r line; do
  [ -n "$line" ] || continue
  n=$((n + 1))
  id=$(printf '%02d' "$n")
  cfg=$out/configs/$id.json
  # The replay reads the persona path relative to the config file, so make it
  # absolute.  Pool records name personas relative to common/etc.
  printf '%s\n' "$line" | jq -c --arg etc "$root/common/etc" \
    '.persona.path |= (if startswith("/") then . else $etc + "/" + . end)' > "$cfg"
  label=$(jq -r '.openrouter_model_id + " at " + .endpoint_tag' "$cfg")
  if [ ! -e "$out/$id.exit" ]; then
    code=0
    (cd "$root/arb" && "$aar" council-replay --basis snapshot --source-output "$src" --snapshot "$snap" \
      --config "$cfg" --out-dir "$out/$id") < /dev/null > "$out/$id.log" 2>&1 || code=$?
    echo "$code" > "$out/$id.exit"
  fi
  status=missing
  vote=-
  if [ -f "$out/$id/result.json" ]; then
    status=$(jq -r '.status // "missing"' "$out/$id/result.json")
    vote=$(jq -r '.vote // "-"' "$out/$id/result.json")
  fi
  echo "$id $status $vote $label"
  if [ "$status" != ok ]; then
    failed+=("$id")
  fi
done < "$pool"

if [ ${#failed[@]} -gt 0 ]; then
  echo "failed records: ${failed[*]}; see $out/NN.log and $out/NN/logs" >&2
  exit 1
fi
