# 结论边界与开放问题 · Open problems

[如何提交研究结果 · Contributing](CONTRIBUTING.md) · [中文首页](README.md) · [English overview](README.en.md)

三个问题分为五个可分别提交的任务。点击左列取得中英文提示词，右列跟踪进展。完整提示词包含公开 Draft PR 的授权，私下研究时可改为仅交付补丁。

| Prompt / 提示词 | 建议起点 | Issue |
|---|---|---|
| [Q1A · 周期支撑上的 E₁ 上界](prompts/Q1A.md) | 先攻非零水平秩一的一个完整固定数据类。 | [#1](https://github.com/Yaohua-Leo/affine-weight-modules/issues/1) |
| [Q1B · 中心商忠实分支的精确复杂度](prompts/Q1B.md) | 先攻零水平 sl₂、满陪集、无非零移位的忠实分支。 | [#2](https://github.com/Yaohua-Leo/affine-weight-modules/issues/2) |
| [Q2A · 单一评价轨道的增长维数](prompts/Q2A.md) | 最小未决例为 N=s=3，GK 维数 5，共同 Casimir 为 0。 | [#3](https://github.com/Yaohua-Leo/affine-weight-modules/issues/3) |
| [Q2B · 固定理想与移位后的 E₀ 下界](prompts/Q2B.md) | 先在一个已证非空的固定层上构造双向同构判据。 | [#4](https://github.com/Yaohua-Leo/affine-weight-modules/issues/4) |
| [Q3 · 直接判定重数函数的可实现性](prompts/Q3.md) | 先研究具有有限、无限混合重数的真周期支撑。 | [#5](https://github.com/Yaohua-Leo/affine-weight-modules/issues/5) |

Q1A 研究所有固定层的上界，Q1B 聚焦中心商忠实分支。二者可能互相推进，请在 PR 中说明交集。Q2A 研究存在性，Q2B 研究非空层的下界。Q2B 可以先交条件引理，须列出尚未证明的前提。Q3 研究给定重数是否可实现。

## 1. 周期支撑上的同构问题

固定可实现的 $(S,F,s)$，其中 $F=\varnothing$ 且支撑有非零的虚根方向周期。记对应同构关系为 $R$。已有 $E_1\le_B R$，其中 $E_1$ 表示实数序列从某项起完全相等。是否也有 $R\le_B E_1$？

[A01 定理 1.1](papers/A/Periodic-supports.pdf) 的双向归约适用于构造出的同构不变 Borel 子类。[B02 推论 1.2](papers/B/Subexponential-modules.pdf) 排除自由群二元移位同构关系的归约。二者仍留下上界问题。

**Question.** Is isomorphism on every such stratum Borel reducible to $E_1$? In particular, what is the exact degree on modules faithful over the central quotient?

## 2. 同时指定原始理想、移位群与增长

对带次数导子的零水平仿射 $\mathfrak{sl}_2$，固定满陪集并要求每个权空间都无限维。
记 $N$ 为压缩后所有有效点的最短截断长度之和，$s$ 为最小正移位，$d_0$ 为 GK 维数。

[D08 推论 6.1](papers/D/Cyclic-growth-injective.pdf) 给出允许原始理想变化时的全部有限增长层。[D10 定理 1.1](papers/D/Fixed-ideal-shifts.pdf) 同时指定非零原始理想与最小正移位，解决最低层及几类较高层。余下的参数范围为

- 所有有效点是一个普通评价轨道，$s=N\ge 3$。
- 共同的 Casimir 值不属于 $(k+\tfrac12)^2-1$，其中 $k$ 为非负整数。
- $N+1<d_0\le 2N-1$，且 $d_0$ 为整数。

**Question.** In this remaining case, which growth dimensions occur at the prescribed ideal and shift? Is the $E_0$ upper comparison sharp on every nonempty higher stratum?

## 3. 重数函数和重构

[R01](papers/R/Affine-weight-support.pdf) 描述支撑和有限重数位置的实现条件。[A03 定理 13.2](papers/A/One-finite-weight.pdf) 从一个有限权空间上全部返回算子的迹恢复所有重数及同构类。该秩公式还没有给出无需算子数据即可判断任意指定重数函数能否实现的判据。即使支撑和重数函数都固定，仍可能有连续统多个不同构的模。

**Question.** Can one characterize the realizable multiplicity functions directly, without quantifying over the return operators?

## 阅读时需区分的假设

- [C01](papers/C/Tail-Hankel.pdf) 中局部化后的单性不能直接降回普通单性。零水平的普通构造见 [C02](papers/C/Simple-socle.pdf)、[C03](papers/C/Shift-free-socle.pdf) 和 [C04](papers/C/Twisted-socle.pdf)。
- [D09](papers/D/Current-finite-weight.pdf) 使用常数 Cartan，不包括次数导子。约化基李代数的中心流可以独立取字符。
- [E06](papers/E/Restricted-zero-shifts.pdf) 的结论有受限性条件，每个向量须被充分高的正模态杀死。
