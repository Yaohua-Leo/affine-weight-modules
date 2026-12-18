# Supports, isomorphism and growth of simple affine weight modules

[中文首页](README.md) · [Paper index](papers/README.md) · [Proof index](papers/PROOFS.md) · [Download the collected papers](https://raw.githubusercontent.com/Yaohua-Leo/affine-weight-modules/main/reader/Affine-classification-2026-12-18.pdf)

How much of a simple weight module can we recover from the positions and dimensions of its weight spaces? The starting point is the support dichotomy. Either the support is a full root-lattice coset or a nonzero integral functional attains a maximum on the support. The papers go on to study reconstruction, isomorphism and growth.

The default setting is an ordinary indecomposable affine Kac–Moody algebra over the complex numbers, including twisted types. The Cartan subalgebra contains the centre and degree derivation. Isomorphisms preserve the derivation unless stated otherwise.

## Research with your own agent

[Share the five prompts](prompts/README.md) · [All research discussions](https://github.com/Yaohua-Leo/affine-weight-modules/issues)

Choose a question, open its prompt and use the copy button on the English or Chinese block. Send it to your own agent. Each task includes a first case to try, exact source locations, proof obligations and draft PR instructions. **Q2A** offers a concrete starting point.

| Copy a prompt | Discussion and progress |
|---|---|
| [Q1A · An E₁ upper bound on periodic supports](prompts/Q1A.md) | [#1](https://github.com/Yaohua-Leo/affine-weight-modules/issues/1) |
| [Q1B · The central-quotient faithful branch](prompts/Q1B.md) | [#2](https://github.com/Yaohua-Leo/affine-weight-modules/issues/2) |
| [Q2A · Realizable growth dimensions on one orbit](prompts/Q2A.md) | [#3](https://github.com/Yaohua-Leo/affine-weight-modules/issues/3) |
| [Q2B · Sharpness of E₀ at fixed ideal and shift](prompts/Q2B.md) | [#4](https://github.com/Yaohua-Leo/affine-weight-modules/issues/4) |
| [Q3 · Intrinsic tests for multiplicity functions](prompts/Q3.md) | [#5](https://github.com/Yaohua-Leo/affine-weight-modules/issues/5) |

The complete prompt authorizes a public draft PR **from your fork** to this repository. For private exploration, replace the publication instruction with “Patch only, no external writes.” If the agent has no push access, it can return a patch and PR text.

A proved special case, counterexample or obstruction to a named method is welcome. Check the tracking issue for overlap. Independent approaches are encouraged. Drafts await mathematical review before any change to the papers or problem status.

[How to contribute](CONTRIBUTING.md) · [Mathematical scope](OPEN-PROBLEMS.md) · [Result template](contributions/TEMPLATE.md) · [Existing PRs](https://github.com/Yaohua-Leo/affine-weight-modules/pulls)

## Main comparison

Fix a realizable triple consisting of the support $S$, the locus $F$ of occupied weights of finite multiplicity, and the degrees $s\mathbb Z$ of homogeneous automorphisms commuting with the derived algebra. Normalize the primitive positive null root by $\delta(d)=1$.

[Theorem 1.1 of A01](papers/A/Periodic-supports.pdf) gives a criterion for classification by countable structures. Such a Borel classification exists exactly when $F$ is nonempty or $S$ has no nonzero period in the direction of $\delta$.

- **One finite weight space.** [A03](papers/A/One-finite-weight.pdf) gives parameters, their identifications and reconstruction. The traces of all degree-zero operators at one fixed finite weight determine the simple module.
- **No null-root period.** [A02](papers/A/Nonperiodic-supports.pdf) recovers a finite Levi root system from the support and determines the isomorphism complexity for each type.
- **Periodic support with all multiplicities infinite.** Every such nonempty stratum contains an invariant Borel subclass with isomorphism of exactly the degree of eventual equality of sequences of reals, $E_1$. The general upper bound by $E_1$ remains open.

## Reading paths

| Question | Where to start |
|---|---|
| Short proof of the support dichotomy | [A03, §§3–4](papers/A/One-finite-weight.pdf), independent of any assumption on multiplicities |
| Realization of supports and finite loci | [R01, Theorems 12.1 and 18.1](papers/R/Affine-weight-support.pdf) |
| Polynomial growth and the other growth regime | [A04, Theorems 1.1 and 5.3](papers/A/Growth-gap.pdf) |
| Level-zero rank one with prescribed shift | [D07](papers/D/Diagonal-weight-jets.pdf), [D08, Corollary 6.1](papers/D/Cyclic-growth-injective.pdf), [D10, Theorem 1.1](papers/D/Fixed-ideal-shifts.pdf) |
| Current algebras without the degree derivation | [D09, Theorems 1.1 and 1.2](papers/D/Current-finite-weight.pdf) |
| Finite-dimensional reductive Levi inputs | [F01, Theorem 7.2](papers/F/Type-A-weight-complexity.pdf) |

The [reader](reader/Affine-classification-2026-12-18.pdf) contains an eight-page Chinese guide and 42 English papers. Its outlines, guide codes and cross-paper bibliography links navigate the collection. Each paper retains its own page and theorem numbering. The [earlier proofs](supplements/README.md), [teaching notes](notes/README.md) and [partial Lean developments](lean/README.md) are separate.

## Status

These are research drafts dated December 2026. The work uses AI-assisted mathematical reasoning, drafting and review in separate model contexts. It has not undergone journal peer review. The results do not give a complete explicit classification of all simple affine weight modules. See [remaining questions](OPEN-PROBLEMS.md) and [reproduction instructions](REPRODUCE.md).

For a precise reference, give the paper title, draft date, theorem number and Git commit. [Reports of errors](https://github.com/Yaohua-Leo/affine-weight-modules/issues) are welcome.
