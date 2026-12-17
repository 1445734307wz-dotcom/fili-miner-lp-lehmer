# Fili–Miner 的 Lᵖ Lehmer 猜想，2 ≤ p ≤ ∞

[English](../README.md) · [论文 PDF](../paper/L2_Lehmer.pdf) · [主定理](../LpLehmer.lean) · [核验记录](../verification/Verification.txt)

本项目给出 [Fili–Miner 原论文第 4 页猜想 1](https://arxiv.org/pdf/0911.1975#page=4) **在整个 $2\le p\le\infty$ 范围内的 Lean 4 证明**。此前已有两份预印本讨论同一范围。这里的统一常数适用于所有这些指数及所有非零、非单位根的代数数 $\alpha$。

$$
[\mathbb Q(\alpha):\mathbb Q]\,
\lVert \log\lvert\alpha\rvert_y\rVert_{L^p(Y,\lambda)}
>\sqrt{2/19}.
$$

这里 $Y$ 是代数闭包的所有位置，$\lambda$ 是 Allcock–Vaaler 测度。次数取 $\alpha$ 本身的次数。主定理覆盖任意实指数 $p\ge2$ 以及无穷端点。经典 Lehmer 猜想对应 $p=1$，本项目未解决该情形，也不对 $1<p<2$ 作出结论。

## 先行工作与常数比较

**研究与公开经过**　我们独立完成了数学证明和 Lean 形式化，并于 2026 年 12 月 17 日公开本项目。**在项目公开后的文献检索中，我们才首次了解到 shou 和 Zichen Huang 的两篇预印本。** 我们在证明和形式化过程中没有使用这两项工作的结果或代码。后来补充引用，是为了注明两项工作公开在先，并说明方法上的重合。

[初始提交](https://github.com/1445734307wz-dotcom/fili-miner-lp-lehmer/tree/b9ec85cf0391769e01f789202a8d4be422cf11f8)已包含论文和完整的 Lean 证明。[随后补充引文的提交](https://github.com/1445734307wz-dotcom/fili-miner-lp-lehmer/commit/c18c1ac3dd210b114b544a461ba883e166376df4)只修改了论文和中英文 README，没有改动任何 Lean 源码。我们沿用了 Dimitrov 的方法，并复用了部分已有的形式化代码，详见[来源说明](NOTICE.md)。

下表按公开时间排列。三项工作使用相同的次数归一化，均覆盖 $2\le p\le\infty$。

| 工作 | 下界常数 | 方法 |
|---|---|---|
| shou，[《A uniform lower bound for the degree-scaled L2 height》](https://doi.org/10.5281/zenodo.24143384)，2026 年 11 月 12 日 | $\sqrt{(\log 2)/5}\approx 0.372330$ | 迹平面上的容量估计、整系数 Padé 逼近与矩形 Hankel 矩阵的子式 |
| Zichen Huang，[《The Lᵖ Lehmer problem and the first minimum of the unit lattice》](https://doi.org/10.5281/zenodo.25188440)，2026 年 12 月 14 日（[第一版](https://doi.org/10.5281/zenodo.25185434)、[Lean 项目](https://github.com/Moonlight-1210/lp-lehmer-unit-lattice)） | $\sqrt{2}/(3+\sqrt{2})\approx 0.320377$ | 配对估计 $\alpha$ 和 $\alpha^{-1}$ 的径向狭缝 |
| [本项目](../LpLehmer.lean)，2026 年 12 月 17 日 | $\sqrt{2/19}\approx 0.324443$ | 对互反单位删去同一射线上被覆盖的线段 |

前两行列出各自预印本报告的结果。我们尚未独立核验这两份证明，也未重新运行 Huang 的 Lean 项目。本项目的常数高于 Huang 的常数，低于 shou 报告的常数。我们不主张首次解决这一范围，也不主张常数最优。

两份先行工作均使用了单条径向狭缝的容量公式。Huang 还使用了[可变半径圆盘](https://github.com/Moonlight-1210/lp-lehmer-unit-lattice/blob/ea2b16a90111a496399d050c540d42abc5c6f628/Paper/Lehmer-Lp.tex#L238-L280)，并对单位推导出[与本文命题 2 相同的截断平方和不等式](https://github.com/Moonlight-1210/lp-lehmer-unit-lattice/blob/ea2b16a90111a496399d050c540d42abc5c6f628/Paper/Lehmer-Lp.tex#L517-L527)。公共圆盘上的容量比较可由 [Renggli 1961 年的不等式](https://doi.org/10.2140/pjm.1961.11.313)推出。[Pritsker 2022 年的论文](https://doi.org/10.1016/j.jnt.2021.07.026)已用关于单位圆对称的共轭元配对来缩短割线，研究最大共轭模。

本项目的 Lean 证明构造了[单缝全纯因子的乘积](../LpLehmer/Geometry/ProductDisk.lean)，并证明了[与 Allcock–Vaaler 空间上范数的对应](../LpLehmer/Measure/Final.lean)。

## 为什么可以从 2 推广到无穷

整个位置空间的总测度为无穷。对任意代数数直接套用概率空间上的范数单调性会留下缺口。证明分两种情况。

1. **代数单位**在所有有限处的对数为零。无穷处的总测度为 1。在这个概率空间上，$L^p$ 范数随 $p$ 增大而不减，故 $p=2$ 的严格下界适用于全范围。
2. **其余非零代数数**至少有一个有限处 $v\mid q$ 的对数非零。令 $d=[\mathbb Q(\alpha):\mathbb Q]$，该位置的分歧指数为 $e$，剩余次数为 $f$。基本集合测度为 $w=ef/d\le1$。仅用这一处，就有 $m_p\ge d w^{1/p}(\log q)/e\ge f\log q\ge\log2$。在 $p=\infty$ 时用 $w^0=1$。

[主文件](../LpLehmer.lean) 中的 AV.sharp_Lp 直接证明严格下界及可积性条件。AV.fili_miner_Lp 先量化一个正常数，再量化指数与代数数。Lean 中的指数类型允许取无穷，有限情形没有限制为整数。

## 项目结构

- [论文](../paper/) 包含黑白排版的 PDF 和一份可独立编译的 LaTeX 源文件。
- [形式化证明](../LpLehmer/) 按几何、算术、欧氏下界、局部域、位置和测度分组。[证明导读](ProofGuide.md) 说明了各模块的依赖关系。
- [复验材料](../verification/) 包含复验脚本、源码摘要和公理清单。最终声明保留在根目录的 [LpLehmer.lean](../LpLehmer.lean)。

## 核验与范围

- [位置与积分](../LpLehmer/Measure/Theorem.lean) 直接使用完成域维数、积分和 Mathlib 的 eLpNorm。[测度唯一性](../LpLehmer/Measure/Final.lean) 说明柱集测度规范确定唯一的 Borel 测度。
- [复验步骤](../README.md#reproduce) 使用 Lean 4.37.0 和固定版本的 Mathlib。编译输出中，主定理只依赖 propext、Classical.choice、Quot.sound。
- [证明导读](ProofGuide.md) 描述狭缝估计、算术步骤和非互反情形。手稿中的其他推论及解析例子不属于此次形式化范围。
- 本项目为研究稿，使用 OpenAI Codex 辅助完成，尚待独立同行审阅。部分代码改编自已有的 Dimitrov 形式化，详见[来源说明](NOTICE.md)。不主张优先权或常数最优性。
