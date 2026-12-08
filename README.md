# Cyclic translate-intersecting families in Lean 4

Partial formalization of Theorem 2 in *Intersecting families on cyclic translates of a fixed set*.

Let $A$ be a finite set of integers, $k=|A|\ge 2$, and $d=\max A-\min A$. Let $v_n(A)$ be the maximum size of a family of subsets of $\mathbb Z/n\mathbb Z$ such that the intersection of each pair of distinct members contains a cyclic translate of $A\bmod n$. The manuscript asserts

$$
n\ge 2^{32kd}\quad\Longrightarrow\quad v_n(A)=2^{n-k}.
$$

**Formalization status.** The general upper bound remains open in this repository. The remaining work includes deriving the Fourier lower bound for every frequency of the specific cyclic weight constructed in the manuscript. The Lean declaration `ArticleTheoremTwo` defines the target proposition.

| Result checked by Lean | Declaration |
| --- | --- |
| A family of size $2^{n-k}$ at every modulus in the stated range | [`article_lower_bound`](Graham/Pattern.lean) |
| Exact maximum for a cyclic pattern consisting of two distinct points | [`cyclic_two_points`](Graham/TwoPoints.lean) |
| The estimate on the number of cut pairs under $n\ge 2^{32kd}$ | [`supplement_cut_budget`](Graham/Threshold.lean) |
| The general extremal conclusion given normalization, blocking support, and the global Fourier lower bound | [`theorem2_at_modulus_of_13_15`](Graham/ManuscriptLemmas.lean) |
| Equivalence of the numerical maximum and the upper-bound-with-attainment formulations used for the two drafts | [`original_iff_rewritten`](Graham/OriginalStatement.lean) |

## Reproduce the checks

Install Lean's version manager [elan](https://lean-lang.org/install/), then run the following commands from the repository root. The toolchain file selects Lean 4.19.0 and the Lake configuration selects mathlib v4.19.0.

```sh
lake update
lake exe cache get
lake build
lake env lean GrahamAudit.lean
```

[The audit](GrahamAudit.lean) prints the target, the explicit hypotheses used by conditional results, and the axiom dependencies of the selected theorems. [The local run](audit.txt) records the output for this snapshot. The GitHub Actions workflow rebuilds the project and runs the audit on pushes and pull requests.
