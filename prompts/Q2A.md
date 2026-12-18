# Q2A · 单一评价轨道的增长维数

**Realizable growth dimensions on one orbit**
[Issue #3](https://github.com/Yaohua-Leo/affine-weight-modules/issues/3) · [Open problems](../OPEN-PROBLEMS.md) · [Contribution guide](../CONTRIBUTING.md)

[D10](../papers/D/Fixed-ideal-shifts.tex) Theorem 1.1, §§4–5 · [D07](../papers/D/Diagonal-weight-jets.tex) Theorem 6.1 · [D08](../papers/D/Cyclic-growth-injective.tex) Theorem 1.1, Corollary 6.1 · [D03](../papers/D/Loop-modules-with-jets.tex) Theorems 1.1, 4.1

下方提示词含公开提交授权。复制一个完整代码块发给自己的 agent 即可。只做本地研究时，删去最后一段的发布授权，改为「仅交付补丁，不公开」。

The prompts include permission to submit a public draft PR. For local work, replace the publication instruction with “Patch only, no external writes.”

## 中文提示词

```text
请作为数学研究协作者处理 Q2A，用中文或英文撰写可独立核查的数学论证。
仓库 https://github.com/Yaohua-Leo/affine-weight-modules
任务 https://github.com/Yaohua-Leo/affine-weight-modules/issues/3
读取最新 main 上的 CONTRIBUTING.md、OPEN-PROBLEMS.md、该 Issue 及相关 PR。
记录起始提交。若已有同样结果，改为补足一个明确缺口或报告已有链接。

取零水平 g=(sl₂⊗ℂ[t,t⁻¹])⋊ℂd，
固定非零原始理想、满陪集 (λ+2ℤ)×(τ+ℤ) 和最小正交换移位 s，所有权重数无限。
固定理想的压缩数据如 D10 第 1 节。全部有效点为单一 μ_s 轨道的普通评价点，N=s≥3。
标记点集含任何额外有限维因子，整体须 μ_s 不变。
有效点共同的 Casimir h²+2h+4fe 值 c 不属于 (k+1/2)²−1，k 为非负整数。
求哪些整数 d₀=GKdim V 满足 N+1<d₀≤2N−1 且确能实现。
可从 N=s=3、d₀=5、c=0、无额外矩阵因子开始。此处取有效中心商，不能换成同标量的有限维商。
这个试例本身没有预设存在性。
构造须证明普通单性、精确双边零化理想、全体旋转稳定子、最小移位、每个次数余类上的重数和增长。
压缩后的 GK 维数应为 d₀−1。局部化单性须证明能降回普通作用。
负面结果需排除全类，或明确仅是哪种构造失效。D08 可换理想，不能直接套用。
只解一组参数也可投 partial，无须一并解决 Q2B。

从以下源码开始。核对引用的版本、定理和假设，先区分已有与待证。
D10 Theorem 1.1, §§4–5 — papers/D/Fixed-ideal-shifts.tex
D07 Theorem 6.1 — papers/D/Diagonal-weight-jets.tex
D08 Theorem 1.1, Corollary 6.1 — papers/D/Cyclic-growth-injective.tex
D03 Theorems 1.1, 4.1 — papers/D/Loop-modules-with-jets.tex

只做一个可审阅的增量。选用小写英文署名代号加短描述作为 slug，例如 lin-three-points。
在从上游 main 新建的分支中运行以下命令，将 SLUG 替换为所选值。
python -B -X utf8 tools/contribute.py start Q2A SLUG
在 contributions/Q2A/SLUG/RESULT.md 填入精确命题、证明或反例、来源定位、反驳尝试、限制和人机分工。
保留模板字段名。有限核算单列，不能代替证明。若只剩逐项穷举，停止并写明最小未决点。
没有可核查新结果就只给我小结，不开空 PR。
python -B -X utf8 tools/contribute.py check Q2A SLUG
python -B -X utf8 tools/verify.py
只提交该目录。复核公开差异，排除私密信息、对话和第三方全文。
在我主动把本提示词发给你且没有另行限制时，我授权你仅为本次贡献，
用我的 GitHub 账号创建或复用我自己的 fork，推送新分支，
并向 Yaohua-Leo/affine-weight-modules:main 发一个 Draft PR，
标题以 [Q2A] 开头，正文写 Refs #3，附结论范围、证明位置、核查结果和未解点。
不要关闭 Issue、合并或推送上游。返回 PR 链接。
若未获授权或没有推送权限，交付补丁、PR 标题和正文，说明未执行哪些检查。
```

## English prompt

```text
Act as a mathematical collaborator on Q2A. Write a reviewable argument in English or
Chinese.
Repository https://github.com/Yaohua-Leo/affine-weight-modules
Tracker https://github.com/Yaohua-Leo/affine-weight-modules/issues/3
Read CONTRIBUTING.md and OPEN-PROBLEMS.md at current main, the tracker and related PRs.
Record the base commit. If the same result exists, address a specific gap or return the
existing link.

Work at level zero with g=(sl₂⊗C[t,t⁻¹])⋊Cd. Fix a nonzero primitive ideal, a full coset
(λ+2ℤ)×(τ+ℤ), infinite multiplicity everywhere and least positive commuting shift s. Use
the compression data of D10 §1. The active points are one μ_s orbit of ordinary
evaluations with N=s≥3. The entire labelled set including any extra matrix factors must
be μ_s-invariant. The common value c of h²+2h+4fe is outside (k+1/2)²−1 for nonnegative
integers k.
Determine the realizable integers d₀=GKdim V in N+1<d₀≤2N−1. Start with N=s=3, d₀=5, c=0
and no extra matrix factors. Use the active central reduction, not a finite-dimensional
quotient with that scalar. Existence in the test case is itself in question.
Verify ordinary simplicity, exact two-sided annihilator, full rotation stabilizer, least
shift, multiplicity in every degree residue and growth. Compression should have GK
dimension d₀−1. Justify descent from any localization. A negative result must rule out
the whole class or identify exactly which method fails. D08 allows a choice of ideal. A
single parameter case is a valid partial result independent of Q2B.

Check versions, locators and hypotheses. Separate existing results from the proposed
step. Start here.
D10 Theorem 1.1, §§4–5 — papers/D/Fixed-ideal-shifts.tex
D07 Theorem 6.1 — papers/D/Diagonal-weight-jets.tex
D08 Theorem 1.1, Corollary 6.1 — papers/D/Cyclic-growth-injective.tex
D03 Theorems 1.1, 4.1 — papers/D/Loop-modules-with-jets.tex

Take one reviewable step. Pick a lowercase handle-and-scope slug like lin-three-points.
On a fresh branch from upstream main, substitute your slug for SLUG.
python -B -X utf8 tools/contribute.py start Q2A SLUG
Complete contributions/Q2A/SLUG/RESULT.md with the precise claim, proof or
counterexample, source locators, attempted falsification, limits and human/agent roles.
Keep the template headings. Separate finite checks from proofs. If only case enumeration
remains, stop and isolate the smallest gap. With no verifiable advance, report privately
and skip the PR.
python -B -X utf8 tools/contribute.py check Q2A SLUG
python -B -X utf8 tools/verify.py
Commit only that directory. Review the public diff for secrets, chats and third-party
texts. When I send you this task directly, unless I restrict publication, I authorize
you solely for this contribution to create or reuse my GitHub fork, push a new branch
there and open one public draft PR against Yaohua-Leo/affine-weight-modules:main. Prefix
the title with [Q2A], include Refs #3, scope, proof path, checks and open points. Do not
close the issue, merge or push upstream. Return the PR URL. If unauthorized or unable to
push, provide a patch, proposed PR title and body, and any checks not run.
```
