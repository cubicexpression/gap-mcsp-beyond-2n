# Version 3 proof audit

The release contains the transitive Lean source dependencies of the deterministic and perfect-soundness results and the companion note's corollaries. It also includes the existing two-anchor and bounded-sharing regression files. The Lake manifest declares no external packages.

| Claim | Declaration entry points |
|---|---|
| Exact sparse MCSP, De Morgan and full binary inner size | `IsolationGapBound.exact_mcsp_5_3_slope_eventually`, `IsolationGapBound.binary_exact_mcsp_5_3_slope_eventually` |
| Exponential-threshold Gap-MCSP | `IsolationGapBound.isolation_slope_beta_eventually`, `IsolationGapBound.binary_isolation_slope_beta_eventually` |
| A fixed finite YES list suffices for the deterministic bound | `IsolationGapBound.sparse_language_test_family_eventually` |
| Fixed YES list and transfer by bounded degree | `IsolationGapBound.sparse_language_test_family_with_support`, `ReedMuller.menu_degree`, `SparseRecognition.lower_bound` |
| Transfer to a Hamming neighborhood | `SparseRecognition.distance_lower_bound` |
| Exact Reed–Muller membership and distance | `ReedMuller.lower_bound`, `ReedMuller.distance_lower_bound` |
| Binary matrix rank and rigidity decision | `MatrixRank.lower_bound`, `MatrixRank.rigidity_decision_lower_bound` |
| Union bound over the YES list and two-anchor bound at error $1/3$ | `PerfectSoundness.exists_accepts_menu`, `PerfectSoundness.two_anchor` |
| Perfect-soundness lower bound at YES error $1/N$ | `PerfectSoundness.sparse_language_eventually`, `PerfectSoundness.gap_mcsp_eventually`, `PerfectSoundness.binary_gap_mcsp_eventually` |

The proofs represent slopes with exact natural-number inequalities. A circuit's error probability is represented by a count in a nonempty, uniformly sampled list of deterministic outcomes. A circuit may occur more than once in that list. The perfect-soundness gap theorems use an explicit lower bound on the YES threshold given by the menu cost. Taking the two thresholds equal gives exact MCSP. The tests instantiate the $72/35$ perfect-soundness bound for exact MCSP over the full binary inner basis.

The real logarithm conversion, the Kraft inequality for general real parameters, and the comparisons and applications of external results are prose arguments. Lean checks the $q=1/7$ Kraft inequality used in the deterministic proof. The auxiliary `SharingLadderAudit.seedSharing_high_div_sixth_of_tal` theorem takes the dyadic Tal shrinkage estimate as an explicit hypothesis. The main deterministic and perfect-soundness theorems require no such estimate.

## Verification records

The replay uses Lean 4.36.0. The axiom audit reports only `Classical.choice`, `Quot.sound`, and `propext`. The recorded declaration audit and replay log are available alongside the sources.

- [Live replay log](records/reproduce.txt)
- [Transitive axiom report](pnp-research/proof-audit.txt)
- [File hashes](CONTENTS.sha256)
