#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Game.lean
lake env lean Gap.lean
lake env lean Sharp.lean
