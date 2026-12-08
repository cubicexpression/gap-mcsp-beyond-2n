#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
case "${1:-}" in
  ""|--paper) ;;
  *) printf 'Usage: %s [--paper]\n' "$0" >&2; exit 2 ;;
esac

printf 'Build and transitive axiom audit\n'
python3 -B pnp-research/scripts/audit_lean.py

for module in MatrixAndDistanceBounds ExactMCSP IsolationGapBound PerfectSoundness SharingLadderAudit; do
  printf 'Fresh kernel check for %s\n' "$module"
  lake -d pnp-research env leanchecker --fresh "PnpResearch.$module"
done

for test in ReedMuller MatrixAndDistanceBounds IsolationGapBound TwoAnchorGap SharingLadderAudit; do
  printf 'Lean regression %s\n' "$test"
  lake -d pnp-research env lean "pnp-research/tests/$test.lean"
done
python3 -B pnp-research/experiments/test_isolation_suffix_certificate.py

if [[ "${1:-}" == --paper ]]; then
  paper_build="$(mktemp -d "${TMPDIR:-/tmp}/gap-mcsp-paper.XXXXXXXX")"
  trap 'rm -rf -- "$paper_build"' EXIT
  for manuscript in paper/unrestricted_gap_mcsp_beyond_2N_v3.tex paper/corollaries_and_implications.tex; do
    tectonic -X compile -o "$paper_build" "$manuscript"
  done
fi

printf 'All requested checks passed.\n'
