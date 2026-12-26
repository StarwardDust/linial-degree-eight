# Counterexamples to Linial’s spanning tree conjecture at minimum degree eight

**YuWen LI** · 26 December 2026 · v1.0.0 · Lean 4.19.0

For every real constant c and every order threshold N there is a connected simple **8-regular** graph on n ≥ N vertices in which every spanning tree has fewer than 2n/3 + c leaves. This answers the minimum-degree-eight case in the negative. No conclusion about degrees six or seven is needed or claimed.

[English paper (PDF)](Linial8.pdf) · [TeX source](Linial8.tex) · [中文图解与证明 (PDF)](Linial8-zh.pdf) · [Theorems in Lean](lean/Linial8.lean) · [Build log](lean-check.txt)

## Two families

For each integer k ≥ 2 we join k identical blocks in a ring. Each block has two rooted attachments. Connecting both roots to the ring forces two additional vertices inside the central part, even when the roots have a common neighbor.

| Family | Order n | Degrees | Minimum connected domination number | Maximum leaves | 2n/3 minus maximum leaves |
| --- | ---: | --- | ---: | ---: | ---: |
| A | 40k | 8 and 9 | 14k − 2 | 26k + 2 | 2k/3 − 2 |
| B | 35k | 8 only | 12k − 2 | 23k + 2 | k/3 − 2 |

The counts are exact. The gap grows without bound in both families. In B, for example, increasing k by three adds 105 vertices, increases the conjectured main term by 70, and increases the optimal leaf count by just 69.

## Reproduce the proof

Use Python 3.10+ and Lean 4.19.0. The proofs use only the Lean distribution. The Python code requires only the standard library. If using elan, enter the lean directory first so the pinned toolchain is selected.

```sh
cd lean
python check.py
```

With a standalone toolchain, pass an absolute path to the Lean executable as the only argument to check.py. The script uses a temporary build directory, checks 14 proof modules, checks the original theorem types and the two-block case, and replays 330 logical declarations in the Lean kernel. The dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The optional certificate generator make_blocks.py writes FamilyA.lean and FamilyB.lean into its working directory. Regeneration is unnecessary for verification.

The graph definitions use a complete duplicate-free list, symmetric loopless adjacency and connectivity by cuts. A spanning tree is an inclusion-minimal connected undirected spanning subgraph. A leaf has exactly one neighbor. `ExactLeaves` includes the universal upper bound and a tree attaining it.

- `Linial.family_A` and `Linial.family_B` prove the degree conditions, orders and optimal leaf counts for every k ≥ 2.
- `Linial.unbounded_deficit` takes natural numbers D and N and proves that some connected simple 8-regular graph of order n ≥ max(N,9) has a spanning tree and satisfies 3L + D < 2n for every spanning tree with L leaves.
- `Linial.not_linial_eight` rules out a uniform natural-number loss D. To pass to the real statement in the note, choose D ≥ max(0, −3c). This last conversion is explained in the paper.

## Optional numerical checks

From the directory containing this README, run

```sh
python verify_linial8.py
python ring_dp8.py 2 3 7 12 30 100
```

The first script constructs witnesses and checks degrees and local minima. The second independently optimizes connected domination on selected finite examples by dynamic programming. Their vertex names may differ from the Lean numbering.

## Context and contributions

Kleitman and West record the conjecture on [p. 99 (1991)](https://doi.org/10.1137/0404010). We build on [Anh Luong’s constructions for minimum degrees at least nine](https://hexagonmath.org/2612.07341v2), especially Sections 2, 4, 5 and Remark 8. We use two rooted attachments in each block and coordinate their connections to its center.

YuWen LI chose the degree-eight case and requested formal verification. ChatGPT and Codex generated the constructions, mathematical arguments, manuscript, formal proofs and verification scripts under human direction. This material has not been independently peer reviewed. No claim of publication priority is made.
