# Q1A · 周期支撑上的 E₁ 上界

**An E₁ upper bound on periodic supports**
[Issue #1](https://github.com/Yaohua-Leo/affine-weight-modules/issues/1) · [Open problems](../OPEN-PROBLEMS.md) · [Contribution guide](../CONTRIBUTING.md)

[A01](../papers/A/Periodic-supports.tex) Theorem 1.1, §§1, 7 · [B01](../papers/B/Isomorphism-complexity.tex) §§2, 4, 6 · [B02](../papers/B/Subexponential-modules.tex) Corollary 1.2 · [B03](../papers/B/Finite-presentations.tex) Theorem 1.1

下方提示词含公开提交授权。复制一个完整代码块发给自己的 agent 即可。只做本地研究时，删去最后一段的发布授权，改为「仅交付补丁，不公开」。

The prompts include permission to submit a public draft PR. For local work, replace the publication instruction with “Patch only, no external writes.”

## 中文提示词

```text
请作为数学研究协作者处理 Q1A，用中文或英文撰写可独立核查的数学论证。
仓库 https://github.com/Yaohua-Leo/affine-weight-modules
任务 https://github.com/Yaohua-Leo/affine-weight-modules/issues/1
读取最新 main 上的 CONTRIBUTING.md、OPEN-PROBLEMS.md、该 Issue 及相关 PR。
记录起始提交。若已有同样结果，改为补足一个明确缺口或报告已有链接。

研究对象为复数域上的不可分解普通仿射 Kac–Moody 代数，允许扭型，固定 Cartan、中心及次数导子 d，
δ(d)=1。同构必须保留 d。
固定可实现的支撑 S、有限重数权集 F=∅ 和与导出代数作用交换的齐次自同构次数群 sℤ，s≥0。
要求 S+tδ=S 对某个 t>0 成立。
目标是证明或否定每个这样的完整同构关系 R 都满足 R ≤_B E₁。E₁ 表示实数序列从某项起完全相同。
固定数据分别有归约和所有数据共用一个归约是不同结论。
先尝试一个非零水平、非扭仿射 sl₂、固定满陪集与 s=1 的完整层。
写清列有限矩阵编码，给出 Borel 映射 f，并分别证明 V≅W 推出及由 f(V) E₁ f(W) 推出同构。
反向路线须在一个实际可实现的层上证明不可归约。
A01 的 E₁ 下界、精确 E₁ 子类、B02 排除的归约或几乎处处的控制都不足以证明全域上界。
指出构造覆盖了哪些未由特定模型给出的模。若只证明某一完整层，标为 partial。

从以下源码开始。核对引用的版本、定理和假设，先区分已有与待证。
A01 Theorem 1.1, §§1, 7 — papers/A/Periodic-supports.tex
B01 §§2, 4, 6 — papers/B/Isomorphism-complexity.tex
B02 Corollary 1.2 — papers/B/Subexponential-modules.tex
B03 Theorem 1.1 — papers/B/Finite-presentations.tex

只做一个可审阅的增量。选用小写英文署名代号加短描述作为 slug，例如 lin-three-points。
在从上游 main 新建的分支中运行以下命令，将 SLUG 替换为所选值。
python -B -X utf8 tools/contribute.py start Q1A SLUG
在 contributions/Q1A/SLUG/RESULT.md 填入精确命题、证明或反例、来源定位、反驳尝试、限制和人机分工。
保留模板字段名。有限核算单列，不能代替证明。若只剩逐项穷举，停止并写明最小未决点。
没有可核查新结果就只给我小结，不开空 PR。
python -B -X utf8 tools/contribute.py check Q1A SLUG
python -B -X utf8 tools/verify.py
只提交该目录。复核公开差异，排除私密信息、对话和第三方全文。
在我主动把本提示词发给你且没有另行限制时，我授权你仅为本次贡献，
用我的 GitHub 账号创建或复用我自己的 fork，推送新分支，
并向 Yaohua-Leo/affine-weight-modules:main 发一个 Draft PR，
标题以 [Q1A] 开头，正文写 Refs #1，附结论范围、证明位置、核查结果和未解点。
不要关闭 Issue、合并或推送上游。返回 PR 链接。
若未获授权或没有推送权限，交付补丁、PR 标题和正文，说明未执行哪些检查。
```

## English prompt

```text
Act as a mathematical collaborator on Q1A. Write a reviewable argument in English or
Chinese.
Repository https://github.com/Yaohua-Leo/affine-weight-modules
Tracker https://github.com/Yaohua-Leo/affine-weight-modules/issues/1
Read CONTRIBUTING.md and OPEN-PROBLEMS.md at current main, the tracker and related PRs.
Record the base commit. If the same result exists, address a specific gap or return the
existing link.

Work over C with an ordinary indecomposable affine Kac–Moody algebra, allowing diagram
twists. Keep the Cartan, centre and degree derivation d, with δ(d)=1. Fix a realizable
support S with S+tδ=S for some positive t, no finite occupied weight space, and
commuting shift group sℤ, s≥0. Shifts are degrees of homogeneous automorphisms commuting
with the derived algebra. Isomorphisms preserve d.
Prove or disprove R ≤_B E₁ on every such entire stratum. Here E₁ is eventual equality of
real sequences. Distinguish a separate reduction for each triple from a uniform one.
Start with one entire nonzero-level untwisted affine sl₂ full coset at s=1. Specify the
column-finite matrix codes. Construct a Borel map f and prove both directions of V≅W iff
f(V) E₁ f(W), or prove nonreducibility on a specific realizable stratum.
The lower bound and exact E₁ subclass of A01, the exclusion in B02 and conull results do
not give this upper bound. Explain coverage beyond the chosen model families. Label a
solution on just one stratum partial.

Check versions, locators and hypotheses. Separate existing results from the proposed
step. Start here.
A01 Theorem 1.1, §§1, 7 — papers/A/Periodic-supports.tex
B01 §§2, 4, 6 — papers/B/Isomorphism-complexity.tex
B02 Corollary 1.2 — papers/B/Subexponential-modules.tex
B03 Theorem 1.1 — papers/B/Finite-presentations.tex

Take one reviewable step. Pick a lowercase handle-and-scope slug like lin-three-points.
On a fresh branch from upstream main, substitute your slug for SLUG.
python -B -X utf8 tools/contribute.py start Q1A SLUG
Complete contributions/Q1A/SLUG/RESULT.md with the precise claim, proof or
counterexample, source locators, attempted falsification, limits and human/agent roles.
Keep the template headings. Separate finite checks from proofs. If only case enumeration
remains, stop and isolate the smallest gap. With no verifiable advance, report privately
and skip the PR.
python -B -X utf8 tools/contribute.py check Q1A SLUG
python -B -X utf8 tools/verify.py
Commit only that directory. Review the public diff for secrets, chats and third-party
texts. When I send you this task directly, unless I restrict publication, I authorize
you solely for this contribution to create or reuse my GitHub fork, push a new branch
there and open one public draft PR against Yaohua-Leo/affine-weight-modules:main. Prefix
the title with [Q1A], include Refs #1, scope, proof path, checks and open points. Do not
close the issue, merge or push upstream. Return the PR URL. If unauthorized or unable to
push, provide a patch, proposed PR title and body, and any checks not run.
```
