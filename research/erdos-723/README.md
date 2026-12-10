# Erdős 723 · 十阶射影平面

对阶数不超过 11 的有限射影平面，补充证明 `primePower_or_ten` 给出阶数为素数幂或等于 10。该模块组合了登记归约及阶数 6 的排除证明，留下十阶情形供下文处理。[补充 Lean 证明](OrderTenRemaining.lean) · [上游登记归约](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos723.erdos_723.variants.leq_11.R1.lean)

在十阶射影平面的权重 19 分支中，六条五割线在 19 个支撑点上共有 66 种初始构型。Lean 在任意点、线标号下直接排除 17 种，给出 51 个可核验的内部排法。余下构型中有四种归约到权重 16 问题，45 种需要主搜索覆盖。[官方题目](https://lefttosolve.com/p/Erdos723.erdos_723.variants.leq_11) · [官方归约 PR](https://github.com/lefttosolve2/open-math-agents/pull/226163)

独立穷举给出 56,157,420 个带标号的完整内部排法。穷举保持初始构型的点置换，得到与作者两份代表元列表逐项相符的 650,370 个轨道。随附程序已检验作者记录的 24,882 个终局局部解中的 20,118 个。其中论文第 49 种的四组终局输入还各有一个经 Lean 内核检查的命题反证。整条十阶非存在性的 Lean 形式化还缺主搜索的覆盖证明和权重 16 分支。[Lean 证明及见证](Erdos723Weight19Layouts.lean) · [66 种逐项结果](verification/charts.tsv) · [复算命令](verification/README.md)

数学仓库保存双语手稿与锁定工具链。计算数据由 Curtis Bright 按 CC BY 4.0 发布。[中文说明](https://github.com/mohui666/math/blob/main/preprints/zh/Erdos723Weight19Layouts.pdf) · [英文说明](https://github.com/mohui666/math/blob/main/preprints/en/Erdos723Weight19Layouts.pdf) · [原论文](https://arxiv.org/pdf/2012.04715) · [原始数据](https://doi.org/10.5281/zenodo.4310317)
