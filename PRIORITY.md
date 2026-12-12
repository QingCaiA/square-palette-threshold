# 查新报告与贡献边界

检索截至北京时间 2026 年 12 月 13 日。比较对象是[论文](PAPER.md)内逐项陈述的量词和度数范围。没有把 Lean 通过、未搜到同题或本仓库的上传时间当成优先权证明。

## 一、原题及最接近的直接基线

1. Keevash、Mubayi、Sudakov、Verstraëte 在 [Rainbow Turán Problems，2007 年出版，第 124 页第 4 节第 (2) 项末尾](https://people.maths.ox.ac.uk/keevash/papers/rainbow-turan-journal.pdf#page=16)问，若能用某个正常边染色避开目标，能否只用边色数那么多颜色。他们的其他极值问题不等价于这一问。
2. Gilboa、Hefetz 的 [On degree anti-Ramsey numbers](https://arxiv.org/abs/1507.07381) 于 2015-07-27 公开，[2017 年出版](https://doi.org/10.1016/j.ejc.2016.09.002)。[第 5 节末段](https://arxiv.org/pdf/1507.07381#page=12)的九点例已经否定前一问题。原例的四色强迫和边色数引自原文，本库另给五色规避表作比较。原文的两个无编号追问分别要求无限多个目标各有见证，以及一个非负整数 $k$ 对所有宿主与目标通用，检验至多 $\chi'(G)+k$ 色就能推出所有颜色数下均强迫。第二问的前提包含全部较小的可用色数。
3. [同文命题 1.5、第 8–10 页](https://arxiv.org/pdf/1507.07381#page=8)确定 $AR_d(C_4)=4$。它在使所有正常染色均强迫的宿主中最小化最大度。其上界宿主 $K_{2,4}$ 没有任何规避染色。有限但很大的规避门槛是另一类宿主。其下界证明使用极小反例、低度延拓和 Petersen 完美匹配定理。无桥三正则部分明确用四色，Claim 4.2 的一般延拓允许引入新颜色。这些文字没有直接给出本文对全部次三图的固定五色界。我们不主张五色最优，也不排除改写旧论证即可给常数界。
4. Lane、Morrison 的 [Improved bounds for proper rainbow saturation](https://arxiv.org/abs/2409.15444) 于 2024-09-23 公开，v2 为 2024-10-14，[出版记录](https://doi.org/10.1016/j.disc.2026.115001)。[第 5.1 节问题 5.4](https://arxiv.org/pdf/2409.15444#page=18)问哪些目标的极小强迫图族有限。其子图允许额外边，极小性按通常子图包含，颜色不限。原文涉及三角形、星、四点路和两条独立边。这里的宿主没有孤点，任何真子图都能规避。加一条缺边后变成强迫图是另一种极值方向。我们没有求出新的饱和数。
5. Halfpap、Lidický、Masařík 的 [2024-03-22 预印本](https://arxiv.org/abs/2403.15602)，[2026 年出版](https://doi.org/10.1016/j.disc.2026.115053)，在[问题 4.2](https://arxiv.org/pdf/2403.15602#page=20)特意要求用尽全部标签。[2026-11-29 的公开证明记录](https://isitsolved.com/journal/2611.00402/the-house-graph-has-a-gap-in-its-proper-rainbow-avoidance)及其 [Lean 项目记录](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/670b2b41f381-posed-612-lean-feasible-iff/project/notes/HouseSpectrum.md)报告 $K_5$ 上房子图的谱为 $\{5,7\}$。该项目未在本库重编。这里证明了特定无限族的区间及端点，未解决所有四环宿主的区间性。
6. QingCaiA 的公开前作 [anti-ramsey-palettes，fb0f174](https://github.com/QingCaiA/anti-ramsey-palettes/tree/fb0f174a97426913fd19260d4b13d502cf90ca82) 已经用每个 $K_{2,t}$ 回答第一问，并在四环固定、最大度和边色数均为六时否定第二问。该库也有度至多六的任意大极小四环强迫图。**这两问的原始答案与四环情形的无穷性不重复算作本次新增。** 先前的公开证明和本机对照版本的主提交一致。另核对[点不交三角形打包](https://github.com/QingCaiA/rainbow-triangle-packing/tree/671319952b2ae3e0254a576cf7e8335fab57ec72)，那里使用任意边染色和边数加实际色数，允许不同三角形间重色，不能直接给本题所需的局部异色约束。

## 二、逐项评估

| 命题 | 已有方法可以获得的部分 | 本库证明的具体增量和限制 |
|---|---|---|
| 定理 1 的下端 | 前作 §3 的三列配色在两端具有相同集合，已能把一条边的颜色复制到指定对边。对任意输入图以链传色也已存在。 | 旧链的出口使某一端点度数达到六，旧延拓需三个备用色。新单元从一次排除连续推出 $26=15,56=24,67=45$，再用反向接合保持五度。四行表加共同模偏移保留每个指定顶点染色。包括孤立输入点，允许图没有边。 |
| 定理 1 的上端 | 若存在相容的细化和粗化，对颜色类作合并属于初等划分论。 | 普通规避染色的细化可能造出彩虹四环。这里对每个单元证明除传递色外至多五色，且同一套表有与下端相容、达到 $n+20n^2$ 的细化。端点依赖具体宿主构造，不是所有五度宿主的统一上端。 |
| 定理 2 | [Halfpap 等，引理 2.2](https://arxiv.org/pdf/2403.15602#page=5)已沿同一中心邻域传播相等或不等约束。双星细分等邻域障碍可任意延长，但中心度数也会增长。前作已有度六的截断论证。 | 度五下闭合单链，缺少某一组时在断开处换色。极小化前控制任意强迫子图的阶，所提取极小图只承诺度至多五。 |
| 定理 3、8 | 彩虹树的贪心延伸是标准步骤。例如 [Gilboa–Hefetz 引理 3.1](https://arxiv.org/pdf/1507.07381#page=4)讨论高围长正规宿主中的树。仅有四环的单个见证不能自动产生含额外树枝的彩虹目标。 | 对任意有限简单基图构造统一的附树宿主，约束每个非根像点的父边已用。强迫子图能投回基图，故所有接叶顺序都继承任意大极小强迫图。精确谱公式还需证明根部压缩、逐树边分色和中间数量的回填。$d=\Delta=\chi'\ge1$ 用于度数与谱公式，逐染色和强迫子图投影不需要这一相等假设。没有证明 $k+9$ 最小。 |
| 定理 4、9 | 前作的三列路径束每端要付出三个度。拉丁矩形、局部异色列与冲突计数都已有先例，见 [Keevash 等引理 2.3](https://people.maths.ox.ac.uk/keevash/papers/rainbow-turan-journal.pdf#page=7)和 [Cho、Cummings、Defant、Sonneborn，2014-12-09 预印本](https://arxiv.org/abs/1412.3066)。 | 缺一边的 $K_{3,3}$ 两端只消耗两个度，导出任意无自环且至少有一条边的底多重图的二重边染色等价条件，允许平行边。15 点例给四度下恰需六色。次三图证明用多重四环边及其对边构成匹配。四度任意大门槛与四度任意大极小强迫图两问均未定。 |

底多重图在上表中只排除自环，允许圈。四度尝试的一个具体困难是，同一底点参加三个二元集合时已经需要六条入射边。限制每个底点只参加两份集合又失去了把任意多份比较集中在同一底点的自由。五度单元本身在顶点 1 也已饱和。不能据这些构造的局限排除其他四度实现。

## 三、等价术语和方法先例

* [Bujtás、Tuza，2015-12-01，关于 F-WORM 的引理 6–7 与定理 1–2](https://arxiv.org/pdf/1512.00478#page=6)已有等色部件、传递链、有界度中任意大有限最小色数以及输入图编码。他们对顶点染色，同时禁止单色和彩虹目标。这里的变量必须是同一张简单图的边，异色和重复约束必须由入射与全部四环自动给出。抽象的等色链思想不能据本工作主张首创。
* [Barros、Cavalar、Mota、Parczyk，2020-06-03，§3](https://arxiv.org/pdf/2006.02079#page=10)处理随机宿主中的四环链。[Behague、Hancock、Hyde、Letzter、Morrison，2024-01-12，2025-03-25 修订](https://arxiv.org/abs/2401.06881)研究受限 Ramsey 性质。以三点路作单色禁图时，与要求正常边染色相合。随机图出现阈值和给定最大度下人为构造的最少规避色数不同。
* [Owens 的 2019 年学位论文，第 4 章](https://etd.auburn.edu/handle/10415/6837)研究正常边染且所有圈都不彩虹的 PRCF 问题，包括临界坏图。这里仅禁止四环，允许彩虹三角形。[Gyárfás、Sárközy，2023](https://doi.org/10.1007/s00373-023-02697-x)中的 B-colouring 则要求所有四环都彩虹。这两项不能当作本题最小色数的直接答案。
* [Wu–Yan 的配额问题](https://arxiv.org/abs/2309.05606)量化每色的边数向量。[四环](https://github.com/QingCaiA/rainbow-cycle-budgets)、[双叶](https://github.com/QingCaiA/rainbow-windmill-budgets)、[一般风车](https://github.com/QingCaiA/rainbow-friendship-order)、[书图](https://github.com/QingCaiA/rainbow-book-quotas)、[同端书图粘合](https://github.com/QingCaiA/rainbow-book-gluing)和[二部图](https://github.com/QingCaiA/rainbow-biclique-quotas)提示必须区分共点、共边及两极点不相邻的资源消耗。与[均衡书图](https://github.com/QingCaiA/balanced-rainbow-books)和[均衡六色](https://github.com/QingCaiA/balanced-six)一样，兼容选取需要保留标签位置。这里将行的紧容量转为两个端点共享颜色集合，再把两个端点的选择同时作出。全局配额定理不推出正常性，本文也不推导新的配额增长阶。
* [退化度二分离](https://github.com/QingCaiA/rainbow-degeneracy-two)、[九点障碍](https://github.com/QingCaiA/split-obstructions)、[小型 2-树](https://github.com/QingCaiA/rainbow-triangle-trees)、[仙人掌](https://github.com/QingCaiA/rainbow-cactus-order)、[满足划分仍线性](https://github.com/QingCaiA/rainbow-quota-separations)、[全邻点障碍](https://github.com/QingCaiA/rainbow-cone-obstruction)、[一般 2-树](https://github.com/QingCaiA/rainbow-two-tree-orders)与[环链](https://github.com/QingCaiA/rainbow-cycle-corridors)表明不能把少数结构条件当作普遍充要条件。这里也没有使用增长阶总数假设。[多尺度列配额](https://github.com/QingCaiA/rainbow-quota-packing)、[矩形计数](https://github.com/QingCaiA/rainbow-rectangle-forcing)、[多条路径](https://github.com/QingCaiA/rainbow-theta-quotas)及[路径连接](https://github.com/QingCaiA/rainbow-path-transfer)以不同量词讨论端点和粘合。本文的投影要求对每个强迫子图成立，不能仅验证一次全图扩张。

## 四、检索与局限

按作者名、题名、论文号、问题号和英文原句查询，另交叉组合 proper rainbow avoidance、minimum palette、chromatic index、non-monotonicity、degree anti-Ramsey、minimal forcing graph、proper rainbow saturation、rainbow Ramsey-finite、constrained Ramsey、signal sender、PRCF、subcubic、rainbow square、C4-chain、bipartite patch、Latin rectangle、multicolouring、WORM、surjective spectrum、gap、unicyclic、pendant trees，以及正常边染色、反拉姆齐、四边形、色谱、有界度等。查阅论文和预印本后又按三列部件、二元组转移、附树投影和谱区间分别补查。

公开代码检索包括 GitHub 仓库、Lean、TeX、Markdown、两篇原文编号和上述核心词组合。检索有些已知仓库也不能稳定召回，故对关键前作另按固定提交核查。Semantic Scholar 以 Gilboa–Hefetz 的 DOI 返回的被引题名涉及完全分裂图彩虹匹配及奇偶约束分解。OpenAlex 和部分其他被引明细请求遭遇 429，部分代码检索返回 403。对房子图以可读的公开证明记录为准。未穷尽同期工作、未索引代码、所有语言或付费全文。

在所查范围内未发现完整覆盖五度精确编码及谱、任意接叶顺序的统一转移与谱公式、相应有界度极小性、二元组块等价式的现成证明。下端计数、树上贪心、取极小子图、细化后合并这些单步都有初等或已有来源，次三界和小图例也可能有独立先例。未据此认定数学优先权、方法优先权、首次形式化、外部评审或任何期刊的接受标准。
