# 定理 1 与推论 1 的计费约定

记 L 为 Cost.input s，N 为 s.N（输入实际列出的工序数，含零），q 为 1 + ⌈log₂ m⌉，A 为 n m。各项 Lean 名称均省略 FinalT1 前缀。Cost.input 只计两个二进制维数字段、各工时字段及每条记录一个单位。将工件和机器 ID 字段也计入显式输入长度只会增加长度。特别地，m 可以远大于 L。

## 运行模型

基本费用在索引 RAM 上计数。Cost.pass 对固定大小的单次循环体按读、算、比、写以及循环递增和测试计费。表在构造时计算一次，此后按索引读取。长度不足的循环可用空记录补齐。Lean 的函数、有限集和和式是数组与循环的数学表示，调用者无需为每次索引重新展开全部定义。

* Cost.loadScan_spec、Cost.sparseB、Cost.sparseR、Shop.least_sparse、Shop.longs_card 把 B、r 和最短工时的计算限制在输入记录。Cost.selectLengths_spec 和 Cost.sparseChoices_eq 接上实际倍增循环。
* Cost.powers_eq 给出共享幂表。Cost.num_eq、Cost.readPrefix_ok、Cost.blockPass_ok 证明以 25^q 为公分母的整数计算得到原前缀的下取整。Cost.predecessor 和 Cost.onePass 证明按输入顺序读取同工件上个记录并更新一次即可。Cost.prefixCost 用扫描到当前记录的整个前缀作保守计费，Cost.prefixBudget 将其计入准备费用。Cost.inputExecution 联合验证准备步骤。
* Cost.quotient_ok 和 Cost.quotient_int 对自然数位置和整数位置给出相同的二分结果。取固定上限 2^(q+8)，共做 q+8 次比较。Cost.compact 和 Cost.compact_card 验证去重后每个出现过的键恰有一个代表。Shop.names、Shop.scatter_ok、Shop.issue_eq 和 Shop.process_spec 把矩阵构造、签名和冻结标签接到同一轮执行。
* Output.execute_eq、Output.execute_count、Output.execute_le 验证批次排程和恢复零工序。Shop.total 将三段实际费用和逐轮外部调用相加。
* Cost.extra_cubic 给出外部调用以外的上界 278528 A³。Cost.total_operations 允许每轮都有 A 列，行数至多 A q。取正数 δ=(4.372−(ω+2))/4，使用 ln(2A) ≤ (2/δ) A^δ，同时吸收外部调用的三次对数和轮数贡献的一次对数。Cost.resources 合并基本费用与位费用。

## 位费用

Cost.input_B、Cost.input_logB、Cost.prefix_capacity、Cost.key_fits、Cost.instantiation、Cost.checks_ok 和 Shop.small 给出负载、公共分母和累计分子、索引、位置、试乘、外部矩阵项和输出的界。Cost.sparse_extra 把本地费用限制在 4096 L⁵，Cost.matrixBits 把传入外部子程序的每个显式矩阵编码限制在 64 L⁴。

按定长整数常规运算及顺序查表的保守计费，W=256 L，a 次本地基本操作预留 a(2+(L+a)W)³ 个位操作。此约定允许每次读写扫描整张表，并为每次运算留出逐位乘法的时间。Cost.bitTotal 和 Cost.uniform_polynomial 将该费用和外部子程序自带的位费用合并，得到次数至多 23+4d 的统一多项式，d 来自 Li 的多项式时间实现。证明层次为上述抽象计费模型，未形式化底层图灵机解释器、Lean 编译器的执行时间或 Li 算法内部实现。
