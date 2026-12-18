# Lean 4 · 形式化范围

本目录有两个独立 Lake 工程，均使用 Lean 4.34.0。构建成功表示 Lean 接受实际声明的命题及其证明。若声明带有假设，构建并不会自动解除这些假设。

| Project | Scope | Entry point |
|---|---|---|
| AffDich | Earlier type A proof. Lattice geometry, root strings, cone arguments, loop operators and several assembly steps | [AffDich.lean](type-a/AffDich.lean) · [593 registered declarations](type-a/declarations.tsv) |
| SupportCheck | Abstract operator bounds for families of root modes and the ordered-word argument | [JointPBW.lean](support/SupportCheck/JointPBW.lean) · [Straightening.lean](support/SupportCheck/Straightening.lean) |

**AffDich** 固定 Mathlib 版本 [5ed2965](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435)。声明索引列出 521 个定理、69 个定义和 3 个归纳类型。模块中的论文行号对应早期 A 型稿，可能与修订稿不同。部分从具体权模到抽象假设的对接、外层组装及后面章节仍有缺口。

**SupportCheck** 只使用 Lean 自带的库。它对应[14 页短证](../supplements/Affine-support.pdf)中抽象的算子和排序步骤。具体李代数、权模满足这些假设的解释仍依赖纸面论证。

Neither project formalizes the entire support dichotomy or the full classification series. In particular the Borel comparison theorems and the growth results are paper proofs.

## Build

Install Lean via [elan](https://github.com/leanprover/elan). From the repository root run each command in its own directory.

~~~sh
cd lean/support
lake build
~~~

~~~sh
cd lean/type-a
lake exe cache get
lake build AffDich
~~~

The second project needs access to Mathlib and its dependencies on the first build. The repository includes the Lake manifests and excludes dependency checkouts and compiled caches.
