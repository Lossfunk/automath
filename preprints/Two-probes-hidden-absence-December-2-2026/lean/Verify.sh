#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean ProbeLaw.lean
lake env lean OneEach.lean
lake env lean Complete.lean
