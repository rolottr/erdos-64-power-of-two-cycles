# Prior work and scope · 2026-12-30

All searches and comparisons below were made on **2026-12-30 UTC**. Dates beside results identify the source version or report available at that check. The [catalogue](https://www.erdosproblems.com/64) and trackers still list the general Erdős–Gyárfás question as open. I found no public proof covering the entire mixed-block result below. This is a search report, with no claim of priority or independent verification of other authors’ proofs.

## Closest overlaps

* **Replacement windows.** [Daniel Garcia, 2026-09-04](https://arxiv.org/abs/2609.04686) develops path-length windows for Exoo-type replacements. [Alp Albayrak, 2026-12-02](https://zenodo.org/records/24735880) studies H15 and construction obstructions. [Julian Brooks, 2026-12-15](https://zenodo.org/records/25223765) uses H7 and H15 to avoid powers through 64. [Reid Ryo Kawane, v7, 2026-12-18](https://zenodo.org/records/25365292) supplies the three-port spectra behind the table in this release, up to labeling and counting one connector. Avoidance through a fixed cutoff allows larger power-of-two cycles.
* **Earlier formalization.** [thatnealpatel/proofs, H15Window](https://github.com/thatnealpatel/proofs/blob/523bc69e76a9b500ea3fc45731b69bb0474a4dba/Proofs/Erdos/Erdos64/H15Window.lean) proves arithmetic for the H15 interval and obtains a cycle given a window certificate. The project also [defines H15 for packing arguments](https://github.com/thatnealpatel/proofs/blob/523bc69e76a9b500ea3fc45731b69bb0474a4dba/Proofs/Erdos/Erdos64/SubcubicFunnelH15Packing.lean). Here Lean checks paths, selects strong exits up to the first return, and builds the cycle in the ambient graph for arbitrary mixtures of the three blocks. [David Balsa’s audit](https://github.com/davidbp87-droid/erdos-64-garcia-audit) and [base census](https://github.com/davidbp87-droid/erdos-64-gadget-census-base14) also examine the window method and finite replacements.
* **Bridge doubling has prior Lean proofs.** The [cosmicrouter library](https://github.com/cosmicrouter/erdos-64-lean4/blob/9b9aecd48962ff759783d595e9691b6a2042c212/lean/Erdos64/Lemmas.lean) already contains `bridgeDoubleGraph`, degree lemmas and `hasCycleOfLength_of_bridgeDoubleGraph`. This release gives a Boolean-copy implementation, an equivalence for all lengths and a conditional negation of the exact question. The construction itself is established prior work.
* **Related restrictions.** [Nostos, 2026-12-14 report](https://zenodo.org/records/25206146) studies cubic graphs built from small theta pieces. [Yuriy Aronov, 2026-12-24](https://zenodo.org/records/25613628) studies paths through odd-cycle replacements. [Aleksei Voskresenskii](https://github.com/patators-commits/erdos-64-structural) treats bipartite structure and equivalences involving two attachments. [Bropdrop](https://github.com/Bropdrop/erdos64-lean) covers graph lifts and contraction windows. [Restricted gadget optima](https://hexagonmath.org/pdf/2612.08077v1) concern specified avoidance thresholds, gadget families and bases.

## Live checks

| Source | Finding on 2026-12-30 |
|---|---|
| [Erdős Ledger API](https://erdosledger.com/api/problems/64) | Open, snapshot 2026-12-26, revision `9bb162059bdbf36ddfdc4f097f2b4684fc78dcbc`. Its 72 reports include 34 claims, 33 partials, three verified restricted results, one update and one reference. The [2025-12-21 general claim](https://zenodo.org/records/18008627) is listed as a report, without a change to the status. |
| [Erdős Problems AI](https://erdosproblems.ai/problems/64) and [discussion](https://erdosproblems.ai/api/v1/problems/64/discussion) | Open, falsifiable. The [Duran-Ballester full claim of 2026-08-19](https://zenodo.org/records/22019344) is withdrawn. |
| [Erdős Problem a Day](https://erdosproblemaday.com/problem/64) | Falsifiable. The [2026-11-29 write-up](https://erdosproblemaday.com/day/64-tusar-72-vertex-graph-no-4-8-16-cycles-checked) covers Adrian Tušar’s 72-vertex example. The [2026-12-21 submission by Fabio Italiano](https://erdosproblemaday.com/submission/zp47h5) claims a solution but received a partial verdict. |
| [MathMining](https://mathmining.xyz/) | 52 rows for #64, latest dated 2026-12-28. Verified verdicts cover partial claims by Tušar, Álvaro Martínez, Ivaj and David Balsa. No verified full result. |
| [Palomar](https://data.palomar-registry.org/api/v1/results?q=erdos%2064) | Queried both “erdos 64” and “erdős 64” with pagination. Five matching records are listed below. |
| GitHub [erdos-64](https://github.com/search?q=erdos-64+in%3Aname&type=repositories), [erdos_64](https://github.com/search?q=erdos_64+in%3Aname&type=repositories) and [erdos64](https://github.com/search?q=erdos64+in%3Aname&type=repositories) | Screened repository names, relevant descriptions and README files, then searched Lean code for H7, H15, turn and doubling results. [doublegate](https://github.com/doublegate/Erdos_64) marks its claim withdrawn as of 2026-11-03. See the overlap discussion above. |
| [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/64.lean) | `Erdos64.erdos_64` is an open question. The two solved variants impose degree at least four and diameter at most three. The file hash and type checks are in [statement.py](scripts/statement.py). |
| [Formal Conjectures AI Review](https://github.com/BoltonBailey/formal-conjectures-ai-review/tree/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/64) | Three statement audits, covering the question and both variants. Neither open PR ([2](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/2), [4](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/4)) touches this directory. |

### Palomar records

* 2026-11-28 · [Goldstick’s formalization of Temeller’s degree-four, diameter-three case](https://data.palomar-registry.org/entries/PALOMAR-2026-11-28-000017-v1.json).
* 2026-12-15 · [Bethencourt’s degree-three, diameter-three case](https://data.palomar-registry.org/entries/PALOMAR-2026-12-15-000055-v1.json).
* 2026-12-21 · Voskresenskii’s [finite cubic bounds](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000018-v1.json) and [structural results](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000019-v1.json).
* 2026-12-23 · [Iglesias García’s J29 exclusion](https://data.palomar-registry.org/entries/PALOMAR-2026-12-23-000046-v1.json).

The Ledger also links [Goldstick’s correction check for the 450-vertex example, 2026-12-19](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000172&version=1). Keyword searches can miss related entries.

### Upstream pull requests

Checked changed paths for all 2,544 open PRs in Formal Conjectures using GitHub GraphQL and paginated REST file lists for large changes. Five touched `FormalConjectures/ErdosProblems/64.lean`. Their heads still leave the general question open.

* [4198](https://github.com/google-deepmind/formal-conjectures/pull/4198) includes an older question format in a broad change.
* [7404](https://github.com/google-deepmind/formal-conjectures/pull/7404) adds girth-six cases.
* [8916](https://github.com/google-deepmind/formal-conjectures/pull/8916) covers extremal context and small orders.
* [10617](https://github.com/google-deepmind/formal-conjectures/pull/10617) links the diameter-three proof.
* [11028](https://github.com/google-deepmind/formal-conjectures/pull/11028) adds bipartite structure and two-attachment variants.

[12780](https://github.com/google-deepmind/formal-conjectures/pull/12780) concerns a separate large-girth question. Related results include [Liu and Montgomery](https://arxiv.org/abs/2010.15802) for sufficiently large average degree, [Klaise](https://zenodo.org/records/25327729) for cubic planar graphs and [Fuhong Ma, 2026-12-25](https://arxiv.org/abs/2612.42014) for sufficiently large girth.

## Finite evidence in perspective

[Ducoffe and Dumitru, 2026-09-23](https://arxiv.org/abs/2609.28594) give structure and finite checks. The Ledger describes [Michael Devine’s verification through order 71, 2026-12-25](https://zenodo.org/records/25637305) as proposed, with computational inputs outside Lean. For deficient roots and bridges see [de Vallibus, 2026-12-01](https://zenodo.org/records/24719655), [Wu and Peng, 2026-12-12](https://zenodo.org/records/25121782), [Nicolás Iglesias García’s leaf census](https://github.com/nicogarrr/erdos-64-gyarfas) and [Ivaj’s cubic block analysis](https://github.com/Ivaj1/erdos-64-cubic-blocks). Gate-0 supplies small reproducible tests and explicit examples. It does not extend those exclusion bounds.
