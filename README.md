# Unrestricted Circuit Lower Bounds Beyond 2N for Exact Sparse MCSP and Gap-MCSP

Tom Thistlethwaite · Version 3 · 6 December 2026

I began this project as a technical exercise to see whether a non-mathematician could use AI models to make progress on problems like P versus NP. The work consists of output from four models: OpenAI's 6.2 Astra and 6.2-Sol, and Google's Neon and Carbon.

I began by trying to prove **P ≠ NP**. The question is whether every problem with efficiently checkable solutions can also be solved efficiently. I worked through a proof ladder, starting with simpler kinds of circuits and relaxing the restrictions one rung at a time.

The attempt stalled before the lower bound needed to separate P and NP. It produced the result in this repository, a machine-checked lower bound for the **Minimum Circuit Size Problem (MCSP)**. P versus NP remains open.

[Read the paper](paper/unrestricted_gap_mcsp_beyond_2N_v3.pdf) · [Read the Lean theorem](pnp-research/PnpResearch/ExactMCSP.lean) · [LaTeX source](paper/unrestricted_gap_mcsp_beyond_2N_v3.tex) · [Proof audit](AUDIT.md)

## What is the Minimum Circuit Size Problem?

A truth table lists the output of a Boolean function for every possible input. Given that entire table and a gate budget, MCSP asks whether **some** circuit within the budget produces exactly that table. For example, the table `0001` in row order `00`, `01`, `10`, `11` describes AND, so a budget of one gate is enough.

```mermaid
graph LR
    accTitle: MCSP on the four-bit truth table for AND
    accDescr: The outer circuit reads 0001 and answers yes at a budget of one gate.
    F["Inner function<br/>x AND y"] --> T["Truth table<br/>0001"]
    T --> C["Outer circuit<br/>At most 1 gate?"]
    C --> Y["YES"]
```

There are two circuits to keep straight. The **inner circuit** would produce the function in the table. The **outer circuit** reads the table and decides whether such a small inner circuit exists. The paper counts gates in the outer circuit. **Gap-MCSP** gives it some leeway. It must accept tables with inner size at or below the YES budget and reject tables with inner size above the NO cutoff. It may answer either way in between.

## The proof ladder

I started by counting how many truth tables could have small circuits and asking which partially filled tables could be completed into easy or hard functions. The next rungs studied formulas, where each intermediate result is used just once, and then circuits with controlled amounts of reuse. The early bounded-sharing proof uses Tal’s theorem about how much a formula shrinks when some of its inputs are fixed. Lean checks the transfer from that theorem. [Lean transfer from Tal’s theorem](pnp-research/PnpResearch/CandidateAFromTal.lean)

The intended endpoint was a **hardness magnification** theorem of Oliveira, Pich, and Santhanam. If the specified versions of Gap-MCSP need more than $N^{1+\varepsilon}$ gates for a fixed $\varepsilon>0$, their theorem implies that some problem in NP has no polynomial-size circuits. Every polynomial-time algorithm gives rise to polynomial-size circuits, so that conclusion would imply $P\ne NP$. The dashed arrows mark the part of this route that remains conditional. [Hardness magnification, Theorem 1.4](https://theoryofcomputing.org/articles/v017a011/v017a011.pdf#page=6)

```mermaid
graph TD
    accTitle: The proof ladder and its two outcomes
    accDescr: The work moved from formulas to unrestricted circuits and proved a linear lower bound. The superlinear bound needed for magnification is open.
    A["Count and complete<br/>truth tables"]
    A --> B["Formulas<br/>No gate reuse"]
    B --> C["Circuits<br/>Limited reuse"]
    C --> D["Circuits<br/>Unrestricted reuse"]
    D --> E["Proved<br/>Above 2 gates per bit"]
    D -.-> F["Open<br/>Superlinear bound"]
    F -.-> G["Magnification<br/>would imply P ≠ NP"]
```

## Where the ladder stalled

- **A circuit can reuse the same intermediate result many times.** Turning it into a formula duplicates the computation at each use. A lower bound that charges each copy separately can say very little about the number of gates in the original circuit. The controlled-sharing estimates need explicit limits on this reuse.
- **A few recorded bits can carry a lot of information.** If the OR of an entire table is zero, that single signal tells us every table bit is zero. So fixing a few intermediate signals can destroy all the freedom needed to build a hard completion. How much a test learns about the table and how many physical gates it costs are separate questions.
- **The magnification target requires a growing cost per bit.** The ladder obtained a fixed surplus above two gates per bit with unrestricted sharing. The original target, $N^{1+\varepsilon}$, would make the required number of gates *per bit* grow as $N^\varepsilon$. That bound has to hold across the gap thresholds specified by the magnification theorem. The early bounded-sharing result used a different gap.
- **Randomness changes what a counterexample must show.** Chen, Li, and Yang give a separate magnification route near $2N$ gates for probabilistic circuits that may accept NO inputs in error. A circuit using a short random fingerprint can recognize the proof’s fixed list of required YES tables with very few false positives in about $2N$ gates. Different coin flips can make mistakes on different inputs. The fixed list therefore cannot by itself force one particular NO input to be accepted often enough. This is where I stopped pursuing that route. [Chen–Li–Yang, Theorems 3.9 and 4.3](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.23) · [Paper, Section 9](paper/unrestricted_gap_mcsp_beyond_2N_v3.pdf#page=21)

## What the proof shows

For sufficiently large $N$-bit truth tables, the paper proves that a deterministic exact MCSP decider needs **about 2.058 gates per table bit**, at the thresholds stated below. Its gates can compute any two-input Boolean operation, and the circuit can use any depth and reuse gates freely. The bound is a minimum cost for getting **every** table right.

In 2022, Chen, Li, and Yang asked whether one could prove unconditionally that MCSP requires $2N-o(N)$ gates, even for deterministic circuits. Here $N$ is the number of bits in the truth table. For the exact-MCSP budgets specified below, the deterministic lower bound exceeds their target by a fixed positive fraction of $N$ for all sufficiently large $N$. Their probabilistic magnification theorem requires a different guarantee, as discussed above. [Chen, Li, and Yang, CCC 2022, p. 23:7, immediately after Theorem 1.6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.23/LIPIcs.CCC.2022.23.pdf#page=7)

Two gates per bit is a natural benchmark. A simple circuit can recognize just the all-zero and all-one tables in $2N-3$ gates by checking that adjacent bits agree. Both tables are easy YES examples. The proof goes further by choosing a richer family of easy tables that survives successive circuit simplifications.

```mermaid
graph TD
    accTitle: How the proof rules out too small a circuit
    accDescr: Repeated simplifications save gates per remaining row while preserving required easy tables and sparse acceptance. The resulting circuit violates the two-table lower bound.
    A["Assume a smaller<br/>correct circuit"]
    A --> B["Fix selected bits"]
    A --> C["Fix XOR outputs"]
    B --> D["Fewer gates<br/>per remaining bit"]
    C --> D
    D --> E["Repeat and violate<br/>the two-table bound"]
```

Fixing an XOR output lets the proof recover an omitted bit from the other bits. Each simplification saves gates and keeps the set of accepted strings small. After enough steps, the smaller circuit would still accept both constant tables but would use too few gates to do so while rejecting almost everything else. That contradiction rules out the original small circuit. [Paper, Sections 4–7](paper/unrestricted_gap_mcsp_beyond_2N_v3.pdf#page=8)

<details>
<summary>Exact theorem and error model</summary>

Write $N=2^n$, where $n$ is the number of inputs to the inner function. The limiting coefficient is $2+(\log_2 7-2)/14=2.057668\ldots$. Every fixed coefficient below it is a lower bound for gates per table bit at all sufficiently large widths.

For exact MCSP, the inner budget $s$ can range from $\lceil n^{5/3}\rceil$ through $2^{n-\lfloor n/k\rfloor}$ for each fixed $k\ge 2$. The result covers both the De Morgan and full binary inner bases. The paper also proves the bound for exponential-threshold Gap-MCSP.

The perfect-soundness corollary keeps the same lower bound when every NO input is rejected with certainty and each YES input is rejected with probability at most $1/N$. Size is measured by the largest deterministic circuit that can be chosen by the random coins. [Lean theorems](pnp-research/PnpResearch/IsolationGapBound.lean) · [Perfect-soundness proof](pnp-research/PnpResearch/PerfectSoundness.lean)

</details>

## Verify the artifact

Use Bash, Python 3.10 or later, and Lean 4.36.0. With [elan](https://github.com/leanprover/elan), the included toolchain file selects that version of Lean. The project uses Lean's bundled libraries and has an empty Lake dependency manifest.

From this directory, check the included file hashes and run the proof replay.

```bash
shasum -a 256 -c CONTENTS.sha256
bash reproduce.sh
```

The script builds the Lean sources, checks transitive axioms, freshly replays the kernel on the main modules, and runs the regressions. With [Tectonic](https://tectonic-typesetting.github.io/) installed, run `bash reproduce.sh --paper` to compile the paper and the companion note in a temporary directory. Tectonic may need to fetch its TeX packages and fonts on first use.

## Find the main theorems

Start with the single-output gate list in `ExactMCSP.Circuit`. Each gate applies any Boolean operation to two available wires. The circuit's size is the length of the list. `ExactMCSP.IsYes` says that some circuit within budget computes every row of the given table. `ExactMCSP.lower_bound` then counts the gates in any circuit that decides this predicate. [Standalone Lean statement](pnp-research/PnpResearch/ExactMCSP.lean)

To check just this entry point and its dependencies, run `lake -d pnp-research build PnpResearch.ExactMCSP` from the repository root.

- The deterministic exact-MCSP and Gap-MCSP results are in [IsolationGapBound.lean](pnp-research/PnpResearch/IsolationGapBound.lean).
- The union bound over the fixed YES list and the probabilistic corollary are in [PerfectSoundness.lean](pnp-research/PnpResearch/PerfectSoundness.lean).
- The finite-field and sampler constructions are in [TrinomialField.lean](pnp-research/PnpResearch/TrinomialField.lean) and [KaratsubaSampler.lean](pnp-research/PnpResearch/KaratsubaSampler.lean).

## Cite and reuse

Tom Thistlethwaite. *Unrestricted Circuit Lower Bounds Beyond 2N for Exact Sparse MCSP and Gap-MCSP*. Preprint, version 3, 2026. Machine-readable citation metadata is in [CITATION.cff](CITATION.cff).

The Lean and Python source, verification scripts, and software documentation are released under the [MIT License](LICENSE). Both PDFs and their LaTeX sources are released under [CC BY 4.0](paper/LICENSE).

## Corollaries and Implications

The fixed list of required YES inputs also gives lower bounds for three problems outside circuit minimization. Any deterministic circuit that decides one of these problems exactly using arbitrary two-input gates needs at least $\lambda N$ gates for any fixed positive rational $\lambda$ below $2+(\log_2 7-2)/14 \approx 2.057668$ at sufficiently large input lengths $N$ in the stated family. [Read the companion note (PDF)](paper/corollaries_and_implications.pdf) · [LaTeX source](paper/corollaries_and_implications.tex)

- **Binary matrix rank.** Given all $N=m^2$ entries of an $m\times m$ binary matrix, where $m$ is a power of two, decide whether its rank over $\mathbb{F}_2$ is at most $\lfloor\sqrt m\rfloor$. [Lean theorem](pnp-research/PnpResearch/MatrixAndDistanceBounds.lean#L31)
- **Matrix rigidity decision.** With the same dimensions and rank threshold, decide whether changing at most $\lfloor\sqrt N\rfloor$ entries can bring the rank to that threshold or below. [Lean theorem](pnp-research/PnpResearch/MatrixAndDistanceBounds.lean#L46)
- **Distance to Reed–Muller.** Given $N=2^n$ bits, decide whether changing at most $\lfloor\sqrt N\rfloor$ bits can produce the truth table of an $n$-variable polynomial over $\mathbb{F}_2$ of degree at most $\lfloor\log_2 n\rfloor$. [Lean theorem](pnp-research/PnpResearch/MatrixAndDistanceBounds.lean#L62)

Every required YES table has bounded polynomial degree. Splitting its address into row and column bits turns each monomial into a rank-one matrix. The same tables also lie in the Reed–Muller code for large enough $n$. Allowing the specified number of changes keeps those YES inputs and leaves the enlarged families sparse enough for the proof. [Degree bound and exact code membership](pnp-research/PnpResearch/ReedMuller.lean) · [Catalog sizes](pnp-research/PnpResearch/MatrixRankCount.lean)
