#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd -- "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
image="${OPENCLAW_CONTAINER_IMAGE:-agentcourt-openclaw}"

docker build \
  -t "$image" \
  -f "$script_dir/Dockerfile" \
  "$script_dir"
