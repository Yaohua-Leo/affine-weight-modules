# Q2B · 固定理想与移位后的 E₀ 下界

**Sharpness of E₀ at fixed ideal and shift**
[Issue #4](https://github.com/Yaohua-Leo/affine-weight-modules/issues/4) · [Open problems](../OPEN-PROBLEMS.md) · [Contribution guide](../CONTRIBUTING.md)

[D10](../papers/D/Fixed-ideal-shifts.tex) Theorem 1.1, §5 · [D08](../papers/D/Cyclic-growth-injective.tex) §§5–6 · [D07](../papers/D/Diagonal-weight-jets.tex) Theorem 6.1 · [D03](../papers/D/Loop-modules-with-jets.tex) Theorem 4.1, Corollary 4.2

下方提示词含公开提交授权。复制一个完整代码块发给自己的 agent 即可。只做本地研究时，删去最后一段的发布授权，改为「仅交付补丁，不公开」。

The prompts include permission to submit a public draft PR. For local work, replace the publication instruction with “Patch only, no external writes.”

## 中文提示词

```text
请作为数学研究协作者处理 Q2B，用中文或英文撰写可独立核查的数学论证。
仓库 https://github.com/Yaohua-Leo/affine-weight-modules
任务 https://github.com/Yaohua-Leo/affine-weight-modules/issues/4
读取最新 main 上的 CONTRIBUTING.md、OPEN-PROBLEMS.md、该 Issue 及相关 PR。
记录起始提交。若已有同样结果，改为补足一个明确缺口或报告已有链接。

研究带 d 的零水平仿射 sl₂ 单权模。
逐层固定非零原始理想、满陪集 (λ+2ℤ)×(τ+ℤ)、全部重数无限、最小正移位 s=N≥3 和整数 GK 维数 N+1<d₀≤2N−1。
有效点是单个普通评价轨道，含矩阵因子的全部标记须 μ_s 不变。
共同 Casimir h²+2h+4fe 值排除 (k+1/2)²−1，k≥0 为整数。
D07 给出 E₀ 上界。问在每个非空的上述层上它是否精确。E₀ 是二进序列尾相等。
先选一个可证明非空的层，或给出明确的条件引理。若引用 Q2A，指明具体命题与版本，未决前提公开保留。
目标是构造 Borel 族 x↦V_x，使 x E₀ y 当且仅当 V_x≅V_y，或证明某个非空层有严格更低的复杂度。
逐一证明固定数据不随 x 改变、编码可测、同构保留 d，并按 D03 排除或处理额外旋转和分次相位。
单有连续统多个类型不够。没有非空性证明时不能声称得到实际下界。

从以下源码开始。核对引用的版本、定理和假设，先区分已有与待证。
D10 Theorem 1.1, §5 — papers/D/Fixed-ideal-shifts.tex
D08 §§5–6 — papers/D/Cyclic-growth-injective.tex
D07 Theorem 6.1 — papers/D/Diagonal-weight-jets.tex
D03 Theorem 4.1, Corollary 4.2 — papers/D/Loop-modules-with-jets.tex

只做一个可审阅的增量。选用小写英文署名代号加短描述作为 slug，例如 lin-three-points。
在从上游 main 新建的分支中运行以下命令，将 SLUG 替换为所选值。
python -B -X utf8 tools/contribute.py start Q2B SLUG
在 contributions/Q2B/SLUG/RESULT.md 填入精确命题、证明或反例、来源定位、反驳尝试、限制和人机分工。
保留模板字段名。有限核算单列，不能代替证明。若只剩逐项穷举，停止并写明最小未决点。
没有可核查新结果就只给我小结，不开空 PR。
python -B -X utf8 tools/contribute.py check Q2B SLUG
python -B -X utf8 tools/verify.py
只提交该目录。复核公开差异，排除私密信息、对话和第三方全文。
在我主动把本提示词发给你且没有另行限制时，我授权你仅为本次贡献，
用我的 GitHub 账号创建或复用我自己的 fork，推送新分支，
并向 Yaohua-Leo/affine-weight-modules:main 发一个 Draft PR，
标题以 [Q2B] 开头，正文写 Refs #4，附结论范围、证明位置、核查结果和未解点。
不要关闭 Issue、合并或推送上游。返回 PR 链接。
若未获授权或没有推送权限，交付补丁、PR 标题和正文，说明未执行哪些检查。
```

## English prompt

```text
Act as a mathematical collaborator on Q2B. Write a reviewable argument in English or
Chinese.
Repository https://github.com/Yaohua-Leo/affine-weight-modules
Tracker https://github.com/Yaohua-Leo/affine-weight-modules/issues/4
Read CONTRIBUTING.md and OPEN-PROBLEMS.md at current main, the tracker and related PRs.
Record the base commit. If the same result exists, address a specific gap or return the
existing link.

Work with level-zero affine sl₂ retaining d. Fix a nonzero primitive ideal, full coset
(λ+2ℤ)×(τ+ℤ), all multiplicities infinite, least positive shift s=N≥3 and integer GK
dimension N+1<d₀≤2N−1. The active points form one ordinary evaluation orbit. All labels
including extra matrix factors are μ_s-invariant. Exclude common values (k+1/2)²−1 of
h²+2h+4fe for integers k≥0.
D07 gives the E₀ upper bound. Is this sharp on every such nonempty stratum? E₀ means
eventual equality of bit sequences. Begin with one provably nonempty stratum or a
precise conditional lemma. Cite a specific version and statement for any dependence on
Q2A. Keep open premises explicit.
Construct a Borel family x↦V_x satisfying x E₀ y iff V_x≅V_y, or prove strictly lower
complexity on a nonempty stratum. Verify constant data, Borel coding, preservation of d
and the rotation and grading phases in D03. Continuum many types alone are insufficient.
Do not assert an unconditional lower bound without nonemptiness.

Check versions, locators and hypotheses. Separate existing results from the proposed
step. Start here.
D10 Theorem 1.1, §5 — papers/D/Fixed-ideal-shifts.tex
D08 §§5–6 — papers/D/Cyclic-growth-injective.tex
D07 Theorem 6.1 — papers/D/Diagonal-weight-jets.tex
D03 Theorem 4.1, Corollary 4.2 — papers/D/Loop-modules-with-jets.tex

Take one reviewable step. Pick a lowercase handle-and-scope slug like lin-three-points.
On a fresh branch from upstream main, substitute your slug for SLUG.
python -B -X utf8 tools/contribute.py start Q2B SLUG
Complete contributions/Q2B/SLUG/RESULT.md with the precise claim, proof or
counterexample, source locators, attempted falsification, limits and human/agent roles.
Keep the template headings. Separate finite checks from proofs. If only case enumeration
remains, stop and isolate the smallest gap. With no verifiable advance, report privately
and skip the PR.
python -B -X utf8 tools/contribute.py check Q2B SLUG
python -B -X utf8 tools/verify.py
Commit only that directory. Review the public diff for secrets, chats and third-party
texts. When I send you this task directly, unless I restrict publication, I authorize
you solely for this contribution to create or reuse my GitHub fork, push a new branch
there and open one public draft PR against Yaohua-Leo/affine-weight-modules:main. Prefix
the title with [Q2B], include Refs #4, scope, proof path, checks and open points. Do not
close the issue, merge or push upstream. Return the PR URL. If unauthorized or unable to
push, provide a patch, proposed PR title and body, and any checks not run.
```
