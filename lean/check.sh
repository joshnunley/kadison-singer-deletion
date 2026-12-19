#!/usr/bin/env bash
# Run under lake env or a matching Lean/Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(mktemp -d "${TMPDIR:-/tmp}/deletion.XXXXXXXX")"
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
version="$(lean --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.33.1,"* ]] || { echo 'Expected Lean 4.33.1.' >&2; exit 1; }
modules=(
  RootSum Vertical CancelRoot Deletions RealSlope Slot
  Insertion SlotLaws Homogenize HalfPlane Stable DetTensor
  RealForm Undo Stage Response Breakdown Convergence
  CompactFactors ContinuousSlots Singular Move Law Choose
  Trace Initial Closure Tail Active Tangent
  RankStep RankRay Budget Schedule Envelope Selection
  Label Allocate Partition Gram ColumnPart Paving
  Count Corner Simultaneous Infinite Multiplier Diagonal
  Positive Pure Split Color Localize Squeeze
  Vanishing KadisonSinger Standard Simplex Moments Fork
  Graft Levels Atom Load Sparsity Energy
  Fill Hard Parameters Sharp Tune Threshold
  Unbounded Selector Outcome
  Retreat Saving FiniteEdge StarAttain OrderDrop PriceProduct
  BoundaryStep FloorDet Plateau Deficiency StrictChoice Attainment
  ComplementRank FlatFrame Prescribed FiniteEnvelope
  MirrorMix Wave BranchMix TreeForm TreeSpectrum OuterRead TreeMixed SelectionResults
)
reports=0
for mod in "${modules[@]}"; do
  src="lean/$mod.lean"
  log="$out/$mod.log"
  printf '\nChecking %s\n' "$src"
  if grep -En '(^|[^[:alnum:]_])(axiom|admit|sorry|sorryAx|unsafe|native_decide|run_tac|implemented_by|extern)([^[:alnum:]_]|$)' "$src"; then
    echo "Unexpected construct in $src" >&2
    exit 1
  fi
  if ! lean -DwarningAsError=true -R lean -o "$out/$mod.olean" "$src" > "$log" 2>&1; then
    cat "$log"
    exit 1
  fi
  cat "$log"
  # A report is required for every explicit #print command, in source order.
  sed -n 's/^#print axioms //p' "$src" > "$out/names"
  test -s "$out/names"
  sed -nE "s/^'([^']+)' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$/\1/p" "$log" > "$out/reports"
  if ! diff -u "$out/names" "$out/reports" || grep -Eq 'warning:|error:|sorryAx' "$log"; then
    echo "Check diagnostics and dependencies for $mod" >&2
    exit 1
  fi
  reports=$((reports + $(wc -l < "$out/reports")))
done
for f in lean/*.lean; do
  test -f "$out/$(basename "$f" .lean).olean" || { echo "Omitted $f" >&2; exit 1; }
done
printf '\nChecked %d modules and %d axiom reports.\n' "${#modules[@]}" "$reports"
