# 定理、量词与 Lean 证明对照

[论文](PAPER.md) · [全部公开声明的类型和公理](verification/check.txt) · [审计入口](Audit.lean) · [内核重放程序](Replay.lean)

## 表示约定

* [Sharp/Base.lean](Sharp/Base.lean) 以对称无自环关系表示简单图。颜色函数的非边值无意义。Proper 要求边的两个方向同色，且每个顶点的邻点到颜色的映射为单射。Safe 要求任一四边闭路在两对对顶点各自不同的前提下，有一对对边同色。相邻顶点由无自环保证不同，相邻边由正常性保证异色。[ring_copy 与 safe_avoids](Sharp/LiftTarget.lean)把这个判据与通常的单射彩虹嵌入联系起来。
* Free g q 允许 Fin q 中有空标签。[Exact](Sharp/Interpolate.lean) 还要求每个标签在实际边上出现。Forces 量化所有颜色类型。[MinimalForProperty](Sharp/Trim.lean) 要求顶点集恰是支撑，因此对称边关系的严格包含足以覆盖所有真子图。极小阶数结论是对每个自然数 N 产生阶严格大于 N 的见证。
* [Input 与 VProper](Sharp/Transfer.lean) 以自然数 0 至 n−1 编号输入点。无边和有孤立点的非空输入均可。Lean 用“对每个 q 存在正常顶点配色”表达色数截断，用“对每个 q 有规避染色当且仅当……”表达最小值。宿主的自然数坐标类型可以无限，有限支撑单独证明。
* [Sprout](Sharp/LiftTarget.lean) 从四条单向记录的无向边开始，每步用 Option 增加一个新顶点，并且只添加一条连向原有点的边。这个递归定义直接覆盖所有接叶顺序。Rainbow 使用同一份单射并要求整张边表的颜色无重复。没有证明任意输入图的同构判定器或一般单环图分类。

## 正文到源码

下表除注明的 Low 命名空间外省略 Sharp 前缀。可用表中名称在核验日志中查到完整类型。

| 正文 | 主声明与入口 | 对应范围 |
|---|---|---|
| 定理 1 | [transfer](Sharp/Transfer.lean#L53)、[extension](Sharp/Transfer.lean#L39)、[extract](Sharp/Transfer.lean#L28) | 任意输入，图的度、边色数、阶界、所有指定配色及逆向读出 |
| 定理 1 的精确谱 | [spectrum](Sharp/Spectrum.lean#L62)、[cap](Sharp/Cap.lean)、[split_safe](Sharp/Refine.lean) | 用尽标签的充要条件，包括上端点和无空缺论证 |
| 完全图输入 | [fixed](Sharp/Transfer.lean#L76)、[full_spectrum](Sharp/Spectrum.lean#L85)、[no_test](Sharp/Main.lean#L7) | 每个 n≥5 的门槛及完整谱，任给非负加色常数的反例 |
| 定理 2 | [minimal_squares](Sharp/Main.lean#L16)、[closed 和 long](Sharp/Loop.lean)、[trim 和 large_base](Sharp/Trim.lean) | 有限闭链、任意强迫子图下界及极小化 |
| 定理 3 | [Lift.universal](Sharp/Main.lean#L26)、[Lift.all_thresholds](Sharp/Main.lean#L41)、[Lift.minimal_targets](Sharp/Main.lean#L55) | 同一个宿主对每个接叶顺序都适用。极小子图可依赖目标 |
| 定理 4 的低度部分 | [low_degree](Sharp/Subcubic.lean#L8)、[Low.subcubic](Sharp/LowMain.lean#L55) | 有限支撑及有限类型两个接口，至多三度时五个标签足够 |
| 定理 4 的四度例 | [Pair.triangle](Sharp/Pair.lean#L187) | 明确 15 点简单图、度四、边色数四、规避当且仅当 q≥6 |
| 引理 5 | [cell_relations、force 与 six](Sharp/Force.lean) | 传递、辅助等式及每单元五个额外标签上限 |
| 引理 6 | [local_square](Sharp/Local.lean#L148)、[meet、loc_inj](Sharp/Frame.lean) | 任意活跃单元集合与出口编号，包括裁切后的图 |
| 第 4 节 | [表和带标记四环](Sharp/Table.lean)、[胶合](Sharp/Glue.lean)、[模偏移](Sharp/Pick.lean)、[ordinary 和 prescribe](Sharp/Plug.lean)、[signal 和 conflict](Sharp/Signal.lean) | 两词衔接、普通五色、两端同偏移、任意颜色集上的必要性 |
| 引理 7 | [interpolate](Sharp/Interpolate.lean#L12) | 只需粗染色正常，细染色正常并规避，细色类包含于粗色类 |
| 定理 8 | [Lift.transfer、project、forced、feasible](Sharp/Lift.lean)、[Lift.retract](Sharp/LiftTarget.lean#L167)、[Lift.tree_safe](Sharp/LiftTree.lean)、[Lift.extend](Sharp/LiftColour.lean) | 全图两向、任意子图投影、任意颜色类型与有限可用色数 |
| 定理 8 的谱 | [Lift.exact_lift](Sharp/LiftExact.lean#L147)、[Lift.added_card](Sharp/LiftExactCount.lean)、[Lift.lift_interval 与 lift_no_gap](Sharp/LiftExactInterval.lean)、[Lift.lifted_interval](Sharp/SpectrumLift.lean#L8) | 新树边数、区间并、条件性无缺口与完全图输入的显式端点 |
| 定理 9 | [Pair.transfer](Sharp/Pair.lean#L13)、[Pair.net_iff](Sharp/Pair.lean#L445) | 两端传色，非空边类型，无自环，允许平行边，无须有限性 |
| 第 7 节文献对照 | [Old.five](Sharp/Comparison.lean#L22) | 旧九点例的五色规避上界。四色强迫和原作者优先权引自原文 |
| 第 8 节证明 | [归纳](Sharp/LowPeel.lean)、[闭合判据](Sharp/LowBelt.lean)、[三列](Sharp/LowTripod.lean)、[三叉角](Sharp/LowCube.lean)、[标记匹配](Sharp/LowRungs.lean) | 局部三色块、余图三色、标记边第四色和非四环边第五色 |

## 审计含义

[verify.py](verify.py) 逐文件构建，核对具名声明清单与公理输出，对本库所有声明的传递公理取并集，仅允许 propext、Classical.choice、Quot.sound。重放环境包含外部依赖，事先不含项目模块。遇到不安全、部分定义、项目自设公理或无法核对的同名声明即失败。有限枚举用 Lean 的 decide 或 decide +kernel。没有把 Python 的枚举结果送入证明。审计不验证文献的优先权。
