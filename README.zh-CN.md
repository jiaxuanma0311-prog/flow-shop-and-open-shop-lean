# 流水车间的 Θ(log m) 近似阈值与开放车间的 4/3 不可近似下界

Jiaxuan Ma、Mengyuan Hu、Yong Chen、An Zhang

[英文论文](manuscript/flow-shop-en.pdf) · [LaTeX 源码](manuscript/flow-shop-en.tex) · [核验记录](verification.log)

[总定理](Proofs/PadFinal.lean) 为 `SharpFlow.Paper.verified`。[五项结论](Proofs/PadFive.lean) 中的两个算法、流水车间的三个下界参数、开放车间的精确最优值间隙及近似推论同时使用这一入口。标准计算模型、文献结果和 P ≠ NP 是显式前提。[外部前提与调用条件](ASSUMPTIONS.md) 可与 [项目说明](README.md) 对照阅读。

形式化覆盖近似保证和困难性归约。对于两个上界，Lean 验证了按阶段计费的成本界。论文解释了实现中的基本运算如何计入各阶段。

## 本地核验

安装 Python 3.10 或更高版本、Git、elan，在解压后的项目目录依次执行

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2
```

系统使用 python3 命令时，最后一行改用 `lake env python3 verify.py --jobs 2`。项目指定 Lean 和 Mathlib 4.19.0，首次安装依赖需要联网。默认从源码编译。内存有限时用 `--jobs 1`。同一工具链和外部库下可用 `--resume` 重用本地缓存。校验脚本逐个检查源码摘要，处理依赖、警告及公理核查。压缩包不含本机的编译对象和外部数学库。

## 主结论与定位

| 结果 | 入口文件 | 范围 |
| --- | --- | --- |
| 定理 1 | [CurrentCostCertified](Proofs/CurrentCostCertified.lean) | 确定性算法构造整数排程，以基本运算计费。 |
| 推论 1 | [PadFive](Proofs/PadFive.lean) 和 [TerminalOpt](Proofs/TerminalOpt.lean) | 修改后的同一份排程同时满足 h 和 log(r+2) 两个上界。 |
| 定理 2 | [PadFinal](Proofs/PadFinal.lean) 与 [TailParamsExplicit](Proofs/TailParamsExplicit.lean) | 在选定近似算法之前固定常数。正整数工时至多 (m²+1)m+1，每机恰一道非单位工序，允许任意大的机器数。 |
| 推论 2 | [TailParamsMain](Proofs/TailParamsMain.lean) | 分别取得任意大的 h 和 log(r+2)。每个下界均与真正的最优工期比较。 |
| 定理 3 | [CurrentCostOpenClosed](Proofs/CurrentCostOpenClosed.lean) 和 [TailParamsOpenSparse](Proofs/TailParamsOpenSparse.lean) | 区分最优值 6 和 8 的 NP 困难性，方阵、负载、取值和非零项个数限制，以及 4/3 不可近似下界。 |

## 流水车间下界

- 附录 A 的联合遍历、有效读取质量和相对熵界见 [JointAppendixComplete](Proofs/JointAppendixComplete.lean)、[JointGeneral](Proofs/JointGeneral.lean) 及 [JointPathFamily](Proofs/JointPathFamily.lean)。[PathPolyFinish](Proofs/PathPolyFinish.lean) 接入统一路径生成。
- [DecoderOrder](Proofs/DecoderOrder.lean) 将坐标名规范化为有序电路的输入编号。[GamePolyExec](Proofs/GamePolyExec.lean) 实现单轮游戏更新和多轮组合。[OrbitPolyMain](Proofs/OrbitPolyMain.lean) 生成门表和加工矩阵，并接入假设存在的近似算法。
- [PadSATPacked](Proofs/PadSATPacked.lean) 和 [PadEnumerate](Proofs/PadEnumerate.lean) 对全部可能的查询长度组合辅助表并直接核验赋值。错误猜测不能使不可满足实例通过。[PadCollapse](Proofs/PadCollapse.lean) 与 [PadLift](Proofs/PadLift.lean) 用填充处理所需的两层量词。[PadFind](Proofs/PadFind.lean) 逐位生成好表，[PadEliminate](Proofs/PadEliminate.lean) 代回原始请求。
- [PadThreshold](Proofs/PadThreshold.lean) 和 [PadManuscript](Proofs/PadManuscript.lean) 是带有内部程序前提的中间定理。总定理调用实际构造补齐这些前提。程序按显式有理开工时刻数组表述，最优值允许实数开工时刻。旧搜索电路引理仍可能被间接导入，辅助串消去的实际调用走自归约和填充。

[审计程序](Audit.lean) 遍历定理声明及传递公理。声明数量包括 Lean 自动生成的声明。文献和计算模型是最终定理的参数，审计本身不判断文献表述是否正确。
