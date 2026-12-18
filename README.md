# 仿射单权模的支撑、同构与增长

**Supports, isomorphism and growth of simple affine weight modules**  
[English overview](README.en.md) · [中文导读，8 页](reader/Reading-guide-zh.pdf) · [全部 42 篇论文](papers/README.md) · [下载 488 页合订本](https://raw.githubusercontent.com/Yaohua-Leo/affine-weight-modules/main/reader/Affine-classification-2026-12-18.pdf)

给定一个单权模，知道哪些权出现、哪些权的重数有限，能否恢复这个模？本仓库从支撑二分定理出发，研究哪些数据能判定同构，以及固定这些数据后还有多少种可能的作用。

研究对象为复数域上的不可分解普通仿射 Kac–Moody 代数，包括扭型。除单篇另作说明外，固定 Cartan 子代数、中心和次数导子。所有论文均为研究稿。**任意单权模的逐个同构分类仍未完成。**

## 从哪里读起

| 你想解决的问题 | 建议先读 | 关键位置 |
|---|---|---|
| 原支撑二分定理的证明在哪里？ | [A03 · 一个有限维权空间](papers/A/One-finite-weight.pdf) | 第 3–4 节，第 6–9 页。支撑论证无需有限重数假设 |
| 支撑和有限重数权集有哪些可能？ | [R01 · 支撑分类](papers/R/Affine-weight-support.pdf) | 定理 12.1、18.1 |
| 一个有限维权空间能否决定整个模？ | [A03 · 参数与重构](papers/A/One-finite-weight.pdf) | 定理 1.1、13.2，需知道零次算子的作用 |
| 固定支撑以后，同构分类有多难？ | [A01 · 分类判据](papers/A/Periodic-supports.pdf) 与 [A02 · 无周期支撑](papers/A/Nonperiodic-supports.pdf) | 两篇的定理 1.1，另见 A02 定理 1.2 |
| 什么条件决定增长速度？ | [A04 · 增长二分](papers/A/Growth-gap.pdf) | 定理 1.1、5.3，推论 6.1 |
| 零水平仿射 sl₂ 能有哪些有限 GK 维数？ | [D08 · 指定移位](papers/D/Cyclic-growth-injective.pdf) 与 [D10 · 同时指定原始理想](papers/D/Fixed-ideal-shifts.pdf) | D08 推论 6.1，D10 定理 1.1 |

如果只读一篇，推荐先读 [A01 的 11 页主稿](papers/A/Periodic-supports.pdf)。若需逐步核对证明，下载合订本后可点击绿色编号、书签和卷内参考文献跳转。各文保留独立页码和定理编号。

## 固定三个不变量

记 $S$ 为支撑，$F$ 为其中重数有限的权集。取最小正虚根 $\delta$，归一化为 $\delta(d)=1$。记 $D(V)=s\mathbb Z$ 为与导出代数作用交换的齐次自同构的次数群。$s=0$ 表示没有非零次数的移位。

> 对任意可实现的 $(S,F,s)$，该类单模的同构关系可以用可数结构分类，当且仅当 $F$ 非空，或 $S$ 没有非零的 $\delta$ 方向周期。

- **存在有限重数权。** 一个非零有限维权空间上全部零次算子的迹决定同构类。其他权空间可以是无限维的。
- **支撑没有虚根方向周期。** 支撑决定最后一个有限维 Levi 子代数的根系。A02 按根系给出同构类数目和同构问题的复杂度。
- **支撑有周期且全部重数无限。** 每个这样的非空固定数据类都含有一个同构不变的 Borel 子类，其同构关系与实数序列的尾相等关系 $E_1$ 双向 Borel 归约。整个分支能否归约到 $E_1$ 仍然未知。

这里的“用可数结构分类”指存在到某个可数语言下可数结构同构关系的 Borel 归约。这个判据回答分类所需不变量的复杂度。读者可在[尚未解决的问题](OPEN-PROBLEMS.md)中查看它与显式参数表的区别。

## 资料与复现

- [分篇目录](papers/README.md)列出 40 篇专题稿和 2 篇前期论文的中英文标题、合订页码、PDF 与独立 TeX 源码。[按编号查证明](papers/PROOFS.md)可直接跳到对应的 TeX 行。
- [早期证明与补充](supplements/README.md)保留 A 型 55 页修订稿、14 页短证及两篇补充，方便比较证明方法。
- [讲义和研读笔记](notes/README.md)从根格、根串和凸锥开始介绍 A 型证明。
- [Lean 4 工程](lean/README.md)覆盖部分 A 型论证和抽象算子引理。[复现说明](REPRODUCE.md)提供编译、散列检查、精确例子与合订本核对命令。

## 版本与引用

本版按 **2026 年 12 月 18 日** 的研究稿整理。各稿的日期、文献版本和适用假设以正文为准。引用时建议写出单篇题名、稿件日期、定理编号及所用 Git 提交号。早期稿中提出的问题有些已在后续稿件中处理。

本项目使用 AI 辅助推导、撰写与独立上下文审读。稿件尚未经期刊同行评审，Lean 工程只覆盖所列部分。欢迎通过 [Issues](https://github.com/Yaohua-Leo/affine-weight-modules/issues) 指出问题，附上篇目编号、页码和涉及的假设即可。
