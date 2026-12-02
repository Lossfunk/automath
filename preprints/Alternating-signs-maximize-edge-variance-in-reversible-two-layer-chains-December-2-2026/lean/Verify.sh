#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean ReflectedFinal.lean
lake env lean StartMatters.lean
