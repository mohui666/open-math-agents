# Erdős 723 · 十阶射影平面

在十阶平面的原始权重 19 码字分支中，六条五割线在支撑集上的关联有 66 种代表元。15 种无法排出 37 条三割线，另外 51 种各有一个内部排法。第 2、7 种虽有内部排法，外部交点会让一个支撑点需要三条非三割线，而它只有两条可用。这两项检验共排除 17 种，留下 49 种。序号采用上游列表的顺序，从 1 开始。[官方题目](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11) · [代表元列表](https://github.com/lefttosolve2/open-math-agents/blob/70902732591c01fb510691ee78f98888a5c1eb05/reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R2.lean)

[Erdos723Weight19Layouts.lean](Erdos723Weight19Layouts.lean) 给出从实际关联矩阵到代表元的点置换、15 个内部计数证书、2 个外点反证和 51 份完整的三元组表。Lean 内核检查所有证书。版本为仓库锁定的 Lean 4.33.1。数学仓库配有[中文说明](https://github.com/mohui666/math/blob/main/preprints/zh/Erdos723Weight19Layouts.pdf)与[英文说明](https://github.com/mohui666/math/blob/main/preprints/en/Erdos723Weight19Layouts.pdf)。

十阶非存在性已有计算证明。Bright 等人的 SAT 复核报告了在三割线阶段排除的 15 种构型，论文使用自身的编号。[论文](https://arxiv.org/pdf/2012.04715) · [MathCheck 证书库](https://uwaterloo.ca/mathcheck/download/projective-plane-proofs)
