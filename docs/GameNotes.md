# 第 3.1 节与第 3.2 节开头

对应第 3.1 节与第 3.2 节开头的投影游戏构造。以下模块均在 FinalT2 命名空间内。

## 结论与实际程序

- `GameInput.correct`、`GameInput.large`、`GameInput.prime`、`GameInput.size` 与 `GameInput.input` 对应第 532–539 行。输入为长度至多三的有符号子句列表。固定附加 `2^(cutoff+4)` 个重言式以统一小规模输入，转换为 NAND 方程，证明赋值存在性当且仅当原式可满足。输出只含素数的一元列表与门方程输入，三处辅助字段均为空。调用 `Prime.Search.select_spec`、`Prime.Search.query`、`Prime.Search.logarithmic` 可读出试除次数与最小素数。这里按第 532 行的 SAT 将 3SAT 作为受限输入，NP 归约的入口由主线调用。
- `GameProgram.build` 实例化 `GamePoly.Execute.program_ok` 和 `Build.realize`，输出与实际循环的稠密数组相等。尺度和上限取自 `GapGameWorkBuildScales`、`GapGameWorkBuildFinal`。具体账单的和由 `Build.polynomial_total` 控制。整个编译程序的多项式时间由 `GamePoly.Execute.program_poly`、`GameInput.input` 及通用程序闭包给出，覆盖编号和布线。未从账单或输出长度反推可计算性。
- `GameProgram.verify`、`GameProgram.lemma2` 导出 `GameProgram.Checked` 各字段。固定参数在输入之前选定，`z=1024*a`、`a≥225`，`t+1=P`，`r.w` 满足 `P ≤ r.w^z` 且在满足此式的自然数中最小，即 \(\lceil P^{1/z}\rceil\)。尺寸界均用非负整数的 16 次方不超过 P 表示。`GameFinal.scale` 把最小整数条件还原为实数幂的向上取整，`GameFinal.sixteenth` 把尺寸界还原为定稿的实数幂不等式。YES 给出全边满足标记，NO 对任意两侧标记按实际边索引统一取平均，平行边分开计。由每一轮 `State.cover` 与 `Projection.onto`，两侧均无孤立点。
- `GameTuple.checker`、`GameTuple.described`、`GameTuple.label_size`、`GameTuple.complete` 和 `GameTuple.sound` 处理第 580–588 行的元组语义。迭代输出的门关系描述允许存在性辅助位。为让最终局部检查直接读取元组，在右标签中按入边序号存放各自的证明位。每个左点从其第一条边的相应位置读出自身的证明位，逐槽核对门和投影。正确性证明在 YES 时填入每个入边的左端点证明，在 NO 时由通过检验的元组恢复原左标记，并从右标签的公共部分恢复旧右标记。这种编码不枚举右标签。每个右标签使用 \(T_*^{9a+25}\) 位以内，每个左标签和局部电路的描述各不超过 \(T_*^{30a}\) 位。左边的空槽不参与验算。
- `GameCircuit.batch_poly` 计算逐点布尔电路的前缀表达式。`GameCircuit.name_injective` 验证常量、元组边号、字母位号、证明槽和门号编码无碰撞，`GameCircuit.writes` 逐个左点证明所写表达式解析为上述电路。`GameFinal.lemma2` 是引理 2 的统一入口，一次输出迭代器的最终状态和全体检验器。`GameFinal.Written` 逐边、逐点核验数组的读回值。`Function.invFun` 只用作已证明单射的参考解析器，未进入程序。
- `GameRepeat.robust`、`GameRepeat.repeated` 针对第 647–660 行，无需“每点有某个合法标记”前提。将非法标记造成的失败保留在原边计数内，独立重复 \(4z\) 次后负例命中率不超过 \(1/P^2\)。

## 定稿参数和复用范围

| 证明环节 | 核验入口 |
| --- | --- |
| 端口与谱界 | `RouteMatchingProvider`、`RouteMatchingTransport`、`PortPolyCore`、`PortPolyTable`，从前向匹配表构造反向端口，验证每端口双射、折叠矩阵、固定步长均匀性、计算费用及 8192 正则图的谱界。 |
| 投影游戏 | `GapGameWorkBuildData`、`GapGameWorkBuildCall`、`GapGameLocalDecode`、`GapGameDecode`、`GameDecoder`，将真实的局部解码器接入完备性、列表与均匀入边平均，导出 \(3/T\)。 |
| 插值与编码 | `GamePaper.injective`、`GamePaper.interpolate`、`GamePaper.graph`、`GamePaper.normalized`、`GamePaper.reduction`、`GamePaper.one_round`。`GamePaper.first` 从原始 3SAT 输入计算最高尺度并完成首次下降，给出相同的正负例语义和度数界。按定稿令 \(T=u^8\)，使用 \(8T\) 个端口、试除选取 \(T^2\le Q<2T^2\) 的素数，取真实证明符号的编号的 Q 进制数位作多项式系数，验证前 \(d+1\) 个取值确定符号。实际解码器和图生成器的单轮实例已代入，导出新左右度数、字母表界和新尺度 \(1/u^2\) 的值上界。二阶矩与按入度加权见 `GameCode`、`GameRound`、`GapGameDegree`。 |
| 插值检查 | `GamePaper.InterpolationCheck.recode_iff` 先在固定的 \(d+1\) 个点上插值，再核对编号上界与所有域元素上的值。逆矩阵逐列对单位向量求解，构表阶段遍历候选系数，`setup_cost` 证明检查次数至多 \((d+1)Q^{d+1}\)。构成的矩阵用于所有左点。`GamePaper.Local.slot_bijective` 把真实的边索引一一对应到端口、域元素、查询号、旧入边四元组。`GamePaper.verified_round` 在每个实际的有序局部输入上同时证明定稿降阶的值界、槽位双射，以及元组检验器接受当且仅当某个有效的组合左标记投影到整个元组。检验函数调用已给出的解码器，包含非拒绝、一致输出、范围和所有复制位置。 |
| 多轮构造 | 可执行的多轮构造与时间证明复用 `GamePolyExec` 及上列 `GameProgram.build`，带有下述内部参数差异。 |

**范围限定。** 多轮程序保留原有的 \(8T^2\) 端口与 \(T\le Q<2T\)，以插值多项式在前若干点的取值存二进制位，降低了对域大小的要求。每轮将证明位与入边组成坐标，再交给解码器。该程序与定稿的引理 2 结论一致。`GamePaper.one_round` 单独覆盖定稿的 \(8T\)、\(Q\ge T^2\) 与系数编码，对应的检验逻辑已在 `GamePaper.verified_round` 中实例化。另已完成相同端口与系数编码的独立迭代门表，见下节。不能将两项证明合称为逐行核验了同一套执行过程。主线若直接使用 `Build.realize` 的门关系，则其矩阵使用压缩后的原标记与局部证明位，独立的元组版本用于证明引理 2 的原陈述。
## 外部前提及适用条件

- [Fleming、Hopkins、Yoshida，定义 10.1–10.2、式 (37) 与引理 10.5](https://arxiv.org/pdf/2604.02582v2#page=53) 对每个正的局部指数给出阈值及正的 α、γ、A，允许变化的输入元数与统一的证明位置、种子集合、查询次数上限及证明字母表。实现选取原始电路指数 1/64，给转码留出余量，按 1/32 计算。列表长度 ≤ 2T，平均按位置及种子计，并保留重复查询。对应 `GapGameApplyLocal.Local`、`GapGameWorkDecoder.Provider`。\(M=T^{30a}\) 与解码器域条件由 `GapGameApplyLimits.domain`、`GapGameApplyFormat.step_size` 和 `GapGameWorkBatch.atScale` 验证。\(30a\alpha\ge1\)、\(30a\gamma\ge24\) 在 `Parameters.choose` 中导出。
- 逐个给定电路返回完整查询和门表的统一多项式程序作为 `GamePoly.Decode.Canonical` 明列。依据 [Dinur、Harsha，第 6.1.2 节](https://www.tcs.tifr.res.in/~prahladh/papers/DH/DH2013.pdf#page=28) 及 [FHY，第 10.3 节](https://arxiv.org/pdf/2604.02582v2#page=56) 的代数构造。此处需要可统一生成有限域运算和布线，单凭尺寸界并不能推出这一前提。`DecoderOrder` 将操作限制为有序坐标，`GamePolyDecode` 验证真正传入的编码，`GamePolyExec` 组合每轮更新及有界迭代。
- [Cohen，引理 2.4 与第 3 节](https://arxiv.org/pdf/1604.03544#page=3) 和 [FHY，定义 4.1、命题 4.2](https://arxiv.org/pdf/2604.02582v2) 对应 `SharpFlow.Tests.Ports.Numbered.Provider`、`PortPoly.Routine`。只需前向匹配表及对折叠矩阵的谱性质。逆置换和地址读取在本地验证。定稿参数 \(d=8T\) 由 `GamePaper.graph` 代入。
- [Dinur、Steurer，推论 1.3 与第 2.1 节](https://arxiv.org/pdf/1305.1979#page=4) 在 `JointExternalDS` 的 `SharpFlow.Advice.Eliminate.Literature.DS14` 中的量词形式为有限字母表、均匀边位置及单值投影，重复次数限制为正整数的四倍。`GameRepeat.robust` 构造共同字母表并核验单值性及基游戏值。
- `Registers.Native`、`UniformWork.CheckOps` 和显式树大小的计算是通用机器模型闭包。旧源码中另有搜索与辅助串消去，但这里的程序直接从 `formula xs` 得到单个游戏，未调用旧 `PadFinal` 的结论。

## 定稿所用插值与门表的独立核验

`GamePaper.Table.Program` 由两输入的有限状态转移生成 AND、NOT、COPY、常量五类门。门表的读回、填充及转移正确性见 `GameTable`。`GamePrefix` 将解码器按高位在先排列的位串还原为序号，证明逐步乘二加一位时的 Q 进制进位公式。`GameArithmetic` 和 `GameGate` 计算所有域元素上的取值，也将前 \(d+1\) 个取值乘逆矩阵并逐系数核对。门内容可按有限索引决定，见 `GamePaper.Table.mask`。

`GameChip` 的 `Table.extract` 和 `Table.insert` 分别读出并填充实际解码器的门表。`GameRows` 合并同一旧右点的全部入边并检验公共输出，`GameJoined` 的 `joined`、`maskJoined`、`sizeJoined` 代入 `Work.Decoder` 和原始门表，`GameCarry` 的 `carryRows` 生成新一轮可直接读取的 `Source`。令内部参数 \(U\) 满足旧尺度为 \(U^8\)，行的位数不超过 \((U^8)^{a+1}\)，合并的门表不超过 \(U^{9a}\) 位。新一轮仍可按原有的稠密门关系编码，见 `GapGameApplyDescription`。

`GamePaper.Squared.descend` 实际选取 \(8T\) 端口和 \(T^2\le Q<2T^2\) 的素数，生成这套门表并证明下一轮的度数、值界与可望远镜相消的边数界。这里将解码器的内部尺度设为 \(T^2\)，从而容纳大小约为下一尺度 16 次方的域。解码误差取 \(1/T^2\)，列表上限取 \(2T^2\)，负例不变量为 \(4/T^4\)。`GameSquared` 直接验证组合误差 \(9/T^2\) 及降阶后的新不变量。它和使用 \(1/T\) 误差的 `GamePaper.verified_round` 是两种不同的参数选择。`GamePaper.Squared.iterate` 按给定轮数从最高尺度重复实际降阶。这个附加的门表实现独立于 `GameFinal.lemma2` 中已有多项式时间证明的程序，没有把前者的表规模界当作后者的程序时间。

## 外部接口核对

`Canonical.raw` 接收公共参数、字母表与输入位置个数、位宽和用连续整数编号的 NAND 记号。`OrderedReturns` 返回种子个数、查询个数、证明字母表大小、局部门数，以及每个位置和种子对应的证明查询地址、输出端口、输入端口和原始门表。`GamePoly.Decode.Order.number_poly`、`Order.parsed` 和 `Canonical.routine` 在 Lean 内完成编号和对应关系。它没有接收旧游戏图、迭代状态、排程或减度程序。统一输出这些表及其一致编号的算法仍是对文献构造的外部要求，不能把它表述成由 FHY 的数值尺寸不等式自动推出。
`GameFinal.tables_unique` 证明给定解码器后所有 `Tables` 一致。门关系的判定表示不能附带额外的归约选择，实际写出门表的计算费用仍由 `Canonical.poly` 及后续本地程序证明承担。
