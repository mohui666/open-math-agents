# 十阶射影平面的 66 种权重 19 构型

A1 指六条五割线与 19 个支撑点的关联矩阵。A2 指同一支撑上的 37 条三割线，它们恰好覆盖 A1 留下的 111 个点对。逐项结果使用上游登记号，同时给出论文号。[全部 66 种明细](charts.tsv) · [两套编号的显式置换](labels.tsv) · [Lean 源码](https://github.com/mohui666/math/blob/main/lean/Proofs/Erdos723Weight19Layouts.lean)

| 检验 | 已得到的结论 | 验证方式 |
| --- | --- | --- |
| 内部排法 | 15 种无法完成 A2，其余 51 种各有一个明确见证 | Lean 检查反证及三元组表 |
| 外部交点 | 第 2、7 种无法扩展成平面，累计直接排除 17 种 | Lean 线束计数 |
| 权重 16 | 第 6、7、31、34、57 种都导出权重 16 码字。第 7 种已直接排除，另四种依赖权重 16 分支 | Lean 对称差与行空间 |
| 固定支撑点编号 | 56,157,420 个完整 A2，三割线的行顺序不重复计数 | 独立的精确覆盖穷举 |
| 对称性 | 650,370 个轨道。作者两份完整代表列表逐轨道对应，每种构型的轨道大小之和与精确覆盖数相等 | 穷举保持 A1 的点置换，比较完整的 37 个三元组 |
| 等价排法 | 3,300 个被剔除的 A1 和 2,029,512 个被剔除的 A2 前缀均有已记录的等价代表。A2 文件共含 3,272,167 个已记录前缀 | 检查每个行、列置换和置换后的矩阵 |
| A1/A2 搜索证书 | 一份 A1 和 64 份 A2 证书已通过。论文号 6、20 的 DRAT 复核在保存检查点时中止。各 CNF 前段与原始公式相同，后段逐条对应完整赋值和被剔除的赋值 | 比对阻断子句，运行 DRAT-trim |
| 外部配对 | 5,762 个 A2 轨道缺少五割线上的配对，其中 604 个属于第 2 种，另外 5,158 个分布在待主搜索的十种初始构型。要求六条线同时配对且每对三割线只用一次，再排除第 27 种中的 507 个，共 6,269 个 | Lean 证明必要条件，C++ 对全部代表检验完美匹配 |
| 终局 | 作者留下的 24,882 组局部赋值分布在 18 种构型，本次已核验其中 17 种的 20,118 组，论文号 9 的 4,764 组尚待核验 | MapleSAT 重建证明，DRAT-trim 正向复核。SHA-256 随结果保存 |

45 种初始构型需要主搜索覆盖。表中终局栏的 0 表示原档没有记录终局输入，横线表示该构型在主搜索前处理。要完成整题，除终局核验外，还须证明所有可能的平面都必然落入这批输入。主搜索的完整覆盖证书约为 110 TiB，作者提供了生成脚本。整条十阶定理的 Lean 形式化尚未闭合。[检查点](checkpoint.json) · [已核验的终局及输入指纹](final.json) · [作者论文，第 5 节和附录](https://arxiv.org/pdf/2012.04715) · [Waterloo 证书说明](https://uwaterloo.ca/mathcheck/download/projective-plane-proofs)

## 复算

数据来自 Curtis Bright 的 Zenodo 记录，许可为 CC BY 4.0。以下是本次下载核对过的原站 MD5。原始求解器保留各自随附的许可证。[作者数据与代码](https://doi.org/10.5281/zenodo.4310317)

| 下载文件 | MD5 | 解包目录 |
| --- | --- | --- |
| lams-problem-code.7z | 311baa7b7ed343a9371ffe355329f1a9 | 含有 weight19 的程序目录 |
| w19-a1.7z | fc4fc83ec82ea5b6291f44e0f9a229ea | A1 |
| w19-a2.7z | a899fc2acbeb3cddfe052837bbebe0d5 | A2 |
| w19-main.7z | 063d615695e99671fffa5bc0ef618dd3 | MAIN，终局复核只需 final-cnf/ |

从本目录运行，将变量替换为实际的绝对路径。编译使用 C++17，证书脚本使用 Python 3。

```sh
export WEIGHT19=/path/to/weight19
export A1=/path/to/unpacked-w19-a1
export A2=/path/to/unpacked-w19-a2
export MAIN=/path/to/unpacked-w19-main
builddir=$(mktemp -d)

c++ -O3 -std=c++17 enumerate.cpp -o "$builddir/enumerate"
c++ -O3 -std=c++17 audit.cpp -o "$builddir/audit"
c++ -O3 -std=c++17 orbits.cpp -o "$builddir/orbits"
c++ -O3 -std=c++17 isomorphisms.cpp -o "$builddir/isomorphisms"

"$builddir/enumerate" "$WEIGHT19"
"$builddir/audit" "$WEIGHT19" labels.tsv
"$builddir/orbits" "$WEIGHT19" "$A2"
"$builddir/isomorphisms" "$A2"
```

`enumerate` 选择一个未覆盖的点对，逐个尝试包含它的三角形。`orbits` 枚举六条线的置换及各列类型内的全部点置换。把某一代表映到指定代表的置换数等于稳定子大小。程序用群阶除以稳定子大小得到轨道大小，并核对两个列表的代表间一一对应。哈希只选取候选，实际匹配比较完整三元组表。

`labels.tsv` 的 `row0…row5` 与 `point0…point18` 分别是从论文标号到登记构型标号的置换。点线标号从 0 开始，两套构型编号从 1 开始。`audit` 复核每种构型的 114 个关联位置、每一行的三个点及所有点对的唯一覆盖，然后检验六条五割线上的配对。

终局程序使用数据包中 MapleSAT 的 `projplane_w19_main` 分支，提交为 `ac31c285676c650b4aa8dbbea3d7d0a8c28cb25f`。Linux 可运行原项目的 `weight19/main/compile.sh`。在 macOS，本次仅为该版求解器补上读取峰值内存的统计函数。也可直接编译这两个工具后复算。

```sh
python3 build_solvers.py "$WEIGHT19" "$builddir"
export MAPLESAT="$builddir/maplesat"
export DRAT_TRIM="$builddir/drat-trim"
python3 certificates.py "$A1" "$A2" --drat-trim "$DRAT_TRIM"
python3 replay_final.py "$MAIN/final-cnf" "$MAPLESAT" "$DRAT_TRIM" "$builddir/final.json"
```

终局脚本在增量证明末尾加入各组假设的否定子句，然后检验全部引理。它要求增量证明实际使用零个 RAT 步骤，以保证每个子句都是原始公式的逻辑推论。整份公式若直接推出空子句也通过。复核单个构型可加 `--case 49`，此例含四组假设。

论文第 49 种的四个终局局部解还配有 Lean 核心反证。程序对照原始公式和该行的假设，核对每个核心子句的来源，再把 LRAT 提示逐条转换成普通的 Lean 命题证明。Lean 内核检查每个证明项。运行命令可加 --keep 保存生成的四个 .lean 文件。

```sh
python3 check_terminal_cores.py "$MAIN/final-cnf/49" --lean /path/to/lean-4.33.1/bin/lean
```

对主搜索的九份具体公式，CaDiCaL 也生成了独立通过 DRAT-trim 的反证。可用 check_main_instance.py 指定论文号、块编号和 A2 序号复核，程序会逐份输出公式指纹。这九份只覆盖各自的局部输入。[九份主搜索样本](main_examples.json)

数学仓库根目录的 Lean 复核命令为 `python3 scripts/check_proofs.py Erdos723Weight19Layouts`。本次使用仓库锁定的 Lean 4.33.1，在 Mac 完成编译、公理审计及独立复算。[中文说明](https://github.com/mohui666/math/blob/main/preprints/zh/Erdos723Weight19Layouts.pdf) · [官方仓库三项归约](https://github.com/lefttosolve2/open-math-agents/pull/226163)
