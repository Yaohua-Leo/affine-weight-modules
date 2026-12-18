# Q1B · 中心商忠实分支的精确复杂度

**The central-quotient faithful branch**
[Issue #2](https://github.com/Yaohua-Leo/affine-weight-modules/issues/2) · [Open problems](../OPEN-PROBLEMS.md) · [Contribution guide](../CONTRIBUTING.md)

[A01](../papers/A/Periodic-supports.tex) Theorem 1.1 · [A04](../papers/A/Growth-gap.tex) Corollary 6.1 · [C02](../papers/C/Simple-socle.tex) Theorem 1.1 · [C03](../papers/C/Shift-free-socle.tex) Theorem 1.1 · [E06](../papers/E/Restricted-zero-shifts.tex) Theorem 1.1

下方提示词含公开提交授权。复制一个完整代码块发给自己的 agent 即可。只做本地研究时，删去最后一段的发布授权，改为「仅交付补丁，不公开」。

The prompts include permission to submit a public draft PR. For local work, replace the publication instruction with “Patch only, no external writes.”

## 中文提示词

```text
请作为数学研究协作者处理 Q1B，用中文或英文撰写可独立核查的数学论证。
仓库 https://github.com/Yaohua-Leo/affine-weight-modules
任务 https://github.com/Yaohua-Leo/affine-weight-modules/issues/2
读取最新 main 上的 CONTRIBUTING.md、OPEN-PROBLEMS.md、该 Issue 及相关 PR。
记录起始提交。若已有同样结果，改为补足一个明确缺口或报告已有链接。

设 g 为复仿射代数，固定 Cartan、水平 k、次数导子 d 及周期支撑 S，所有占用权的重数均为无穷。
固定与导出代数作用交换的齐次自同构次数群 sℤ。
只研究 Ann_{U(g)} V=(c−k) 的单权模，即忠实于中心商的模。
确定这一分支同构关系的精确 Borel 难度。E₁ 是实数序列尾相等。
先取非扭仿射 sl₂，k=0，S=(λ+2ℤ)×(τ+ℤ)，s=0 即没有非零移位。
C03 已给出编码族，A01 已给出下界。
目标是控制整个固定层，包括不属于构造族的模，或给出严格超过 E₁ 的归约障碍。
若只处理该层，标为 partial。
写出中央零化理想与分支的 Borel 识别、双向比较以及 d 的作用。
不能把对导出代数的单性当作假设，除非从当前条件推出。不要额外假设受限性、有限表示或有限阶评价。
对比 E06 的受限假设，说明哪些步骤在去掉它后仍成立。与 Q1A 的重合部分注明。

从以下源码开始。核对引用的版本、定理和假设，先区分已有与待证。
A01 Theorem 1.1 — papers/A/Periodic-supports.tex
A04 Corollary 6.1 — papers/A/Growth-gap.tex
C02 Theorem 1.1 — papers/C/Simple-socle.tex
C03 Theorem 1.1 — papers/C/Shift-free-socle.tex
E06 Theorem 1.1 — papers/E/Restricted-zero-shifts.tex

只做一个可审阅的增量。选用小写英文署名代号加短描述作为 slug，例如 lin-three-points。
在从上游 main 新建的分支中运行以下命令，将 SLUG 替换为所选值。
python -B -X utf8 tools/contribute.py start Q1B SLUG
在 contributions/Q1B/SLUG/RESULT.md 填入精确命题、证明或反例、来源定位、反驳尝试、限制和人机分工。
保留模板字段名。有限核算单列，不能代替证明。若只剩逐项穷举，停止并写明最小未决点。
没有可核查新结果就只给我小结，不开空 PR。
python -B -X utf8 tools/contribute.py check Q1B SLUG
python -B -X utf8 tools/verify.py
只提交该目录。复核公开差异，排除私密信息、对话和第三方全文。
在我主动把本提示词发给你且没有另行限制时，我授权你仅为本次贡献，
用我的 GitHub 账号创建或复用我自己的 fork，推送新分支，
并向 Yaohua-Leo/affine-weight-modules:main 发一个 Draft PR，
标题以 [Q1B] 开头，正文写 Refs #2，附结论范围、证明位置、核查结果和未解点。
不要关闭 Issue、合并或推送上游。返回 PR 链接。
若未获授权或没有推送权限，交付补丁、PR 标题和正文，说明未执行哪些检查。
```

## English prompt

```text
Act as a mathematical collaborator on Q1B. Write a reviewable argument in English or
Chinese.
Repository https://github.com/Yaohua-Leo/affine-weight-modules
Tracker https://github.com/Yaohua-Leo/affine-weight-modules/issues/2
Read CONTRIBUTING.md and OPEN-PROBLEMS.md at current main, the tracker and related PRs.
Record the base commit. If the same result exists, address a specific gap or return the
existing link.

For an ordinary complex affine algebra g, fix the Cartan, level k, degree derivation d,
periodic support S, only infinite occupied multiplicities and shift group sℤ of
homogeneous automorphisms commuting with the derived algebra. Restrict to simple weight
modules faithful over the central quotient, meaning Ann_{U(g)} V=(c−k). Determine the
exact Borel degree of isomorphism on this branch. E₁ means eventual equality of real
sequences.
Start with untwisted affine sl₂ at k=0 on S=(λ+2ℤ)×(τ+ℤ) and s=0, meaning no nonzero
shift. C03 supplies a family and A01 supplies a lower bound. Control all modules on this
stratum, including those outside the constructed family, or prove an obstruction to the
E₁ upper bound. Label a solution for this stratum alone partial.
Explain how the annihilator condition is Borel, prove the required comparisons and
retain d. Prove any use of simplicity upon restriction. Do not silently assume
restrictedness, finite presentation or finite jets. Explain what survives without the
restricted hypothesis of E06. Identify overlap with Q1A.

Check versions, locators and hypotheses. Separate existing results from the proposed
step. Start here.
A01 Theorem 1.1 — papers/A/Periodic-supports.tex
A04 Corollary 6.1 — papers/A/Growth-gap.tex
C02 Theorem 1.1 — papers/C/Simple-socle.tex
C03 Theorem 1.1 — papers/C/Shift-free-socle.tex
E06 Theorem 1.1 — papers/E/Restricted-zero-shifts.tex

Take one reviewable step. Pick a lowercase handle-and-scope slug like lin-three-points.
On a fresh branch from upstream main, substitute your slug for SLUG.
python -B -X utf8 tools/contribute.py start Q1B SLUG
Complete contributions/Q1B/SLUG/RESULT.md with the precise claim, proof or
counterexample, source locators, attempted falsification, limits and human/agent roles.
Keep the template headings. Separate finite checks from proofs. If only case enumeration
remains, stop and isolate the smallest gap. With no verifiable advance, report privately
and skip the PR.
python -B -X utf8 tools/contribute.py check Q1B SLUG
python -B -X utf8 tools/verify.py
Commit only that directory. Review the public diff for secrets, chats and third-party
texts. When I send you this task directly, unless I restrict publication, I authorize
you solely for this contribution to create or reuse my GitHub fork, push a new branch
there and open one public draft PR against Yaohua-Leo/affine-weight-modules:main. Prefix
the title with [Q1B], include Refs #2, scope, proof path, checks and open points. Do not
close the issue, merge or push upstream. Return the PR URL. If unauthorized or unable to
push, provide a patch, proposed PR title and body, and any checks not run.
```
