# 定理 2 与推论 2 的计算模型和消去步骤

当前方案使用带辅助串的判定、枚举、填充、前缀搜索。旧版显式搜索电路不再是这条证明的依赖。下文文件均在 [Proofs](Proofs) 目录。

## 输入及外部结果

* 对非近似性，D 和 NP 表示确定性与非确定性多项式时间语言，假设 D ⊆ NP 且 D ≠ NP。上界中的基本运算计数不套用到判定机。ThreeSAT 采用 Arora 与 Barak 2007 年 1 月 8 日草稿定理 2.10 第 2 项给出的多项式时间归约。每个子句至多三个带符号文字，变量名为二进制自然数。三个文字的实例可原样读作这个类的实例。空子句、重复及任意变量名由程序处理。
* 时间类和字母表采用 [Meyer 2016](https://www.tu-braunschweig.de/fileadmin/Redaktionsgruppen/Institute_Fakultaet_1/TCS/Lecture_Notes/complexity.pdf) 定义 2.18、2.19、2.21 与引理 3.2。引理 3.2 对固定有限字母表作定长二进制编码，保留机器的确定性或非确定性，时间乘上 O(log |Γ|)。这里只对固定机器应用。对 W 的二叉树前缀表示，空、两个布尔值、二元对均占一个标签，数值用一个标签和二进制数字，末位用不同字母标记。0 也占一位。长度正好是 W.mass。带填充输入的额外字母 # 与原字母不同，用 (x,d) 表示 x 后跟 d 个 #，长度为 x.mass+d。非编码串可以先拒绝。W 的存储和运算见 CurrentCostOpenMass.lean 和 CurrentCostOpenNative.lean。
* PadLift.lean 的 Rules 把普通多带机的闭包规则作为通用模型输入。dt、nt、dtPad、ntPad 是上述两种字母表的确定性、非确定性 O(t) 时间判定。native 为固定显式数据程序的多项式时间上界，取单调多项式包络，neg 互换停机答案，dslow 和 nslow 放宽上界。project 在输入 x 后猜一个不超过 (|part(x)|+2)^k 位的串，用原判定机读二元组。part 是多项式时间程序，且长度不超过输入长度。所读二元组长度至多 room k |x|，见 PadClock.room_ok。固定的多项式开销包含计算 part、截断猜测、拷贝和模拟。unpad 先写出 f(n) 的一元时钟，写入 f(n)−n 个 # 后调用已获得的判定机，费用上界为 (b(n)+t(f(n))+2)^c。这里只调用一般的机器操作，不要求一台机器能判定某个特定调度问题。
* [Meyer 2016，第 7.1 节定理 7.3(b)](https://www.tu-braunschweig.de/fileadmin/Redaktionsgruppen/Institute_Fakultaet_1/TCS/Lecture_Notes/complexity.pdf#page=44) 的正向使用为 Translation。令 g(s)=s²，单调性和下界由 padding 验证，时间可构造性见该讲义定义 4.2、例 4.3。取 f(n)=2^((⌊log₂(n+2)⌋+1)^a)，a≥1。PadClock.clock_large、clock_write 分别验证长度下界和一元输出的 O(f(n)²) 时间。Writer 用三个通用一元操作计费。扫描计数得到二进制位数，固定层数的循环写出整数幂，反复翻倍写出二的幂。每个中间输出的长度不超过最终长度。确定性去填充直接用上述 unpad，允许支付平方写出成本。未引用 PH ⊆ QP 或任意多对数辅助串都可以消去的结论。
* Conventions 的 operations 使用 [Clote，§3.2，定义 3.18 和定理 3.19](https://bioinformatics.bc.edu/clotelab/pub/cloteHandbookRecTheory.pdf#page=27) 的有界递归。UniformWorkCheckBase.lean 给出 CheckOps.loop 的实际参数。每次调用都要给出循环界、初始化、单步程序及整个中间状态的编码长度界。measure 扫描显式表示，Growth 使用输出长度不超过写出时间的多项式上界。TimedCall 在给定的多项式时间预处理后运行固定的已知时间界的判定机，要求对所有原始输入证明具体调用耗时有统一多项式界。Alphabet.execute 写出固定二进制输入和指定的一元空白带，再运行任意已证的确定性多项式时间程序。Alphabet.to_binary 只对一般多项式时间非确定性机器使用固定字母表的转换。未在 Lean 中从零构建图灵机语义。上述模型规则是外部解释，不能根据公理检查把它们称为内核已证明的定理。

## 本文验证的步骤

1. [Karp 与 Lipton 1982，§5 引理 5.1](https://doi.org/10.5169/seals-52237) 作为自归约和枚举方法的出处。本文允许查询长度变化，故重新验证。PadTuples.simultaneous 对所有相关长度取同一组候选。由 SAT 单变量扩展和终点验解得到 correct。PadSATBase.lean、PadSATCore.lean、PadSATNative.lean、PadSATTrial.lean 实现带符号子句的编码、实际行号选择、逐位试探和验解。错误串不能使不可满足的实例通过。
2. PadSATPacked.packed 和 sum_bound 将宽度表按原顺序打包成一个定长串，核对双向对应和位长。PadEnumerate.codes_poly 与 enumerate 在一元工作带上生成全部候选并检验，非法长度通过 clamp 限制。PadCollapse.bound_reduction 吸收从语言输入、子句数、最长查询直到候选串枚举数的各项开销。binary_qp 先对外部三文字 SAT 归约的实际输出取界，再给出调用设备的时间。first_search 在普通输入和带 # 的输入上分别推出多项式非确定性时间包含于确定性准多项式时间。
3. PadLift.padding 只对所需非确定性准多项式语言应用填充。sigma_fast 先处理内层反例证据，取补，再处理外层补全。PadSigma.query_sigma 的判定数据是实际 CheckWork.run，包含表长和证据长度检查。没有辅助串、前缀搜索、坏表判定或两次 SAT 搜索的预设求解器。
4. PadTime.QBound.subpower 在实际素数行上证明对任意固定 k 次幂，充分大时仍不超过原输入长度。PadQuery.prime_poly 处理有限例外。prime_query 还把请求截到允许的前缀长度，故无效的中间请求也有多项式成本。PadFind.build_good、build_poly、find_table 验证每次试 0、否则取 1 的循环及输出好表。PadEliminate.final_search 只将找到的好表代入初始的那一个请求。eliminate 最后推出 D = NP，所用的特殊性质是好表存在且坏表有短的统一可验证证据。
5. PadThreshold.reduction_covers 由当前处理矩阵的近似承诺得到上述公共候选串所需的判定性质。threshold_if_update 同时调用 OrbitPoly.paid_program、eliminate 和 Threshold.ratio。PadManuscript.from_rows 将单轮局部表程序与所有轮的输出、三个参数的量词及真实最优工期衔接。这个中间定理需要单轮局部表。总定理 [PadFinal](Proofs/PadFinal.lean) 直接用 [GamePolyExec](Proofs/GamePolyExec.lean) 的 GamePoly.Execute.rows 提供该程序和证明。

## 解码器的输入顺序

FHY26 的引理 10.5 允许取任意固定正指数。主稿和验证均取 1/64，转码后使用 1/32 的界。参数、编码、单电路输入分别见 GapGameApplyFHY、GapGameWorkBuildData、GamePolyDecode。Work.Description.axis 保存输入次序，Build.Data.description 使用已编号的入射边与位置的笛卡儿积。[DecoderOrder](Proofs/DecoderOrder.lean) 的 Order.number 将坐标换成从零起的连续编号。Order.parsed 核对编号后的读入结果，Canonical.routine 将外部程序的单电路输出转为实际使用的查询和门表。规模结论采用 FHY26 的参数，统一性另依赖该证明采用的 Dinur 与 Harsha 的多项式时间代数解码器，详见 [外部前提](ASSUMPTIONS.md)。

下界模拟中，m.poly 表示完整计算的多项式时间性。[TailParamsAccounting](Proofs/TailParamsAccounting.lean) 中的 same_value、same_physical 与 with_cost 说明重新标注写出费用保持数值及实际输出。写出长度的界只用于序列化。本文算法的基本运算次数在 [CurrentCostCertified](Proofs/CurrentCostCertified.lean) 单独核算。
