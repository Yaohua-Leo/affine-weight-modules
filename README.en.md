# Supports, isomorphism and growth of simple affine weight modules

[中文首页](README.md) · [Paper index](papers/README.md) · [Proof index](papers/PROOFS.md) · [Download the collected papers](https://raw.githubusercontent.com/Yaohua-Leo/affine-weight-modules/main/reader/Affine-classification-2026-12-18.pdf)

How much of a simple weight module can we recover from the positions and dimensions of its weight spaces? The starting point is the support dichotomy. Either the support is a full root-lattice coset or a nonzero integral functional attains a maximum on the support. The papers go on to study reconstruction, isomorphism and growth.

The default setting is an ordinary indecomposable affine Kac–Moody algebra over the complex numbers, including twisted types. The Cartan subalgebra contains the centre and degree derivation. Isomorphisms preserve the derivation unless stated otherwise.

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
