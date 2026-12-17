# Fili–Miner 的 Lᵖ Lehmer 猜想，2 ≤ p ≤ ∞

[English](../README.md) · [论文 PDF](../paper/L2_Lehmer.pdf) · [主定理](../LpLehmer.lean) · [核验记录](../verification/Verification.txt)

我们证明了 [Fili–Miner 原论文第 4 页猜想 1](https://arxiv.org/pdf/0911.1975#page=4) **在整个 $2\le p\le\infty$ 范围内成立**。同一个常数适用于所有这些指数及所有非零、非单位根的代数数 $\alpha$。

$$
[\mathbb Q(\alpha):\mathbb Q]\,
\lVert \log\lvert\alpha\rvert_y\rVert_{L^p(Y,\lambda)}
>\sqrt{2/19}.
$$

这里 $Y$ 是代数闭包的所有位置，$\lambda$ 是 Allcock–Vaaler 测度。次数取 $\alpha$ 本身的次数。主定理覆盖任意实指数 $p\ge2$ 以及无穷端点。经典 Lehmer 猜想对应 $p=1$，本项目未解决该情形，也不对 $1<p<2$ 作出结论。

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
