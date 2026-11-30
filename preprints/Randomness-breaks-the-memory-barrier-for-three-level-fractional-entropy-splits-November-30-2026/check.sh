#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# != 2 ]]; then echo "Usage: ./check.sh /absolute/path/to/lean /absolute/path/to/mathlib"; exit 2; fi
lean="$(realpath "$1")"
ml="$(realpath "$2")"
tmp="$(mktemp -d /tmp/three-value-randomized.XXXXXXXX)"
trap 'rm -rf "$tmp"' EXIT
cp lean/*.lean "$tmp"/
export LEAN_PATH="$tmp:$ml/.lake/build/lib/lean"
for p in "$ml"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
cd "$tmp"
"$lean" --version
git -C "$ml" rev-parse HEAD 2>/dev/null || true
sha256sum *.lean
if grep -nE '^[[:space:]]*(axiom|sorry|admit)([^a-zA-Z_]|$)' *.lean; then exit 1; fi
for m in Scalar Gain SuffixVariance RankBudget SuffixMoment Concentration OccurrenceLaw ChooseCut Reservoir ThreeValues StreamReservoir ReservoirLaw FinalUpper GapHamming SquareRootGap Regime BlockStream StreamReduction; do
  printf '\n=== %s ===\n' "$m"
  "$lean" -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  cat "$m.log"
done
python - <<'PY'
from pathlib import Path
import re
names=set()
for path in Path('.').glob('*.log'):
    text=path.read_text()
    assert 'sorryAx' not in text and "uses 'sorry'" not in text
    for theorem, dep in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S):
        assert set(x.strip() for x in dep.split(',')) <= {'propext','Classical.choice','Quot.sound'}
        names.add(theorem.rsplit('.',1)[-1])
expected={'three_value_streaming_upper','gadget_length','label_count','stream_to_gap_hamming',
          'square_root_gap_regime','suffix_uniform_expectation','suffix_uniform_second_moment',
          'one_pass_reservoir','reservoir_counter_bound','replay_uniform'}
assert expected <= names,expected-names
print('PASS: clean build, all main statements use only standard Lean axioms.')
PY
