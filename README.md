# Erdős #64 · Power-of-two cycles

**Partial results in Lean 4 · v0.1.0**

Nicolas Fernando Martini <nmartini.dev@gmail.com> · Apache-2.0

[Erdős and Gyárfás ask](https://www.erdosproblems.com/64) whether every finite simple graph of minimum degree at least three has a simple cycle of length `2^k` for some natural number `k ≥ 2`. This release proves a sufficient condition for a cycle and a conditional reduction in the opposite direction. **The general question remains open.** No counterexample is supplied.

## Which graphs does the positive theorem cover?

Take a finite nonempty simple cubic base. At each vertex choose any one of H7, H8* and H15. Assign its three ports bijectively to the three neighbours in any order, then connect corresponding ports across each base edge. **Every such replacement, and every graph containing it as a subgraph, has a power-of-two cycle.**

[Blocks.lean](Blocks.lean) specifies the blocks by edge lists (`links`) and numbered ports (`site`). The theorem `Erdos64.Turns.Layout.powerCycle` takes an explicit `Layout`. It allows extra edges. The slot conditions encode cubicity, and the ownership and injectivity conditions separate the copies. The proof checks explicit internal paths in both directions. [Witnesses.lean](Witnesses.lean) constructs layouts for every choice of blocks over a K₄ base inside the complete graph on 60 vertices. The construction uses the given choice internally. The exported witness statement asserts only that a layout exists, without recording that choice as an equality. A separate example checks the degree hypothesis on K₄.

A turn traverses one block from its incoming port to another port, then crosses **one** connecting edge. The table gives attainable integer lengths by port pair.

| Block | 0–1 | 0–2 | 1–2 |
|---|---|---|---|
| H7 | 3–7 | 3–7 | 4–7 |
| H8* | 3–8 | 4–8 | 4–8 |
| H15 | 4–15 | 4–15 | 6–15 |

The distinction between two kinds of turn matters. Nine turns of length 4–7 can only sum to 36–63, missing both 32 and 64. From each entry there is a stronger exit supporting every length in `[a, 2a]` for some `a ≥ 2`. Follow strong exits until the first return to a visited block. Only the closing turn may need the weaker interval `[a, 2a−1]`. Together the turns realize every length from `A` to `2A−1`, where `A ≥ 4` is the sum of the lower endpoints. This includes the smallest power of two at least `A`.

[Turns.lean](Turns.lean) proves this argument as `Erdos64.Turns.powerCycle_of_turns` for any finite simple base with an edge satisfying the two turn conditions. Each piece has distinct vertices before its endpoint, all coloured by its own block. The proof concatenates actual walks and checks simplicity. Whether an arbitrary graph in the question has such structure remains unproved.

## What would a negative answer require?

[Double.lean](Double.lean) joins two copies of a graph by one edge between the copies of a specified root. The bridge belongs to no cycle. The theorem `Erdos64.Leaf.spectrum` gives equivalence of cycle existence at **every** length. In the finite setting, `repaired` proves the degree bound if the root has degree at least two and every other vertex has degree at least three. Under those conditions, `refute_of_leaf` also needs a graph with **no** power-of-two cycle. Finding such a graph is the missing step.

## Statement and verification

The [pinned Formal Conjectures question](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/64.lean) quantifies over `V : Type*`, `G : SimpleGraph V`, `[Fintype V]` and `[DecidableRel G.Adj]`. Its implication is

```lean
G.minDegree ≥ 3 → ∃ (k : ℕ) (v : V) (c : G.Walk v v),
    k ≥ 2 ∧ c.IsCycle ∧ c.length = 2^k
```

[The comparison script](scripts/statement.py) checks the entire upstream file by SHA-256, extracts the proposition and generates temporary Lean type checks. Both positive theorems have exactly its conclusion under their own hypotheses. The leaf theorem gives the negation of its whole universal statement under the stated assumptions, in the universe of the leaf. The checks use Mathlib directly and import no upstream proof.

From a Linux Git checkout with Bash, Git, curl, GNU coreutils, Python 3.10+ and elan on PATH, run

```sh
./verify.sh
```

Network access is needed for the pinned upstream file and initial dependencies. The toolchain is `leanprover/lean4:v4.34.1`, with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The script checks the inventory and dependency revisions, removes local project build outputs, builds four modules and replays each separately with `leanchecker` and `LEAN_NUM_THREADS=1`. It enumerates public declarations from the compiled modules and checks each `#print axioms` result against the allowed set `propext`, `Classical.choice`, `Quot.sound`. Dependency binaries are trusted at the pinned revisions. The final step runs the finite checks below.

## Gate-0 computational evidence

Run `python3 gate0/run.py` independently with the Python standard library. The runner requires an expected exit code of 10 for each script's fault mode and checks seven planted faults with restored controls. These computations are independent of the Lean proofs.

| Script | Reproducible scope |
|---|---|
| [double.py](gate0/double.py) | All 1,099 labelled simple graphs of orders 1–5 with root 0. Cycle lengths agree and 39 doubles meet the degree bound. |
| [leaf.py](gate0/leaf.py) | A rooted near-cubic search at odd orders 5–15 found no candidate. The script checks the turn table and 164 affine K₄ covers, finding 24 first witnesses of length 8 and 140 of length 16. Run it directly for the cycles. |
| [verify_64_compute.py](gate0/verify_64_compute.py) | Five calibration graphs, eight [stored graphs](gate0/witnesses.json), two semidirect Cayley graphs and a subdivided Petersen double. Counts use disjoint pairs of half-paths. |
| [a5.py](gate0/a5.py) | A cubic Cayley graph on A₅ has no 4- or 8-cycle and has a 16-cycle. Vertex transitivity permits checking one root. |

The three stored graphs with a single degree-two vertex have orders 59, 61, 63 and contain 10, 8, 8 cycles of length 16 respectively. The cubic graphs of orders 72 and 76 have 8 and 4 such cycles. The cubic graphs of orders 90, 108 and 120 avoid lengths 4, 8 and 16 but each contains an explicit 32-cycle. The two semidirect examples of orders 78 and 114 have 48 and 40 cycles of length 16 through the identity. No claim is made about optimality, exhaustive coverage of the original searches or a new numerical bound.

See [prior work and overlap](PRIOR_WORK.md), especially Garcia and Kawane on replacement blocks, the existing H15 formalization and the earlier Lean bridge construction. Citation metadata is in [CITATION.cff](CITATION.cff).
