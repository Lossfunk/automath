#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean ManyMethods.lean
lake env lean MethodParity.lean
lake env lean HighExact.lean
lake env lean HighSummary.lean
