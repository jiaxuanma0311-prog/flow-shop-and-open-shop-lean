# 定稿附录 A 的路径模块

入口为 `T2.PathMain`，命名空间为 `FinalT2.Path`。以下分项核验用于附录 A 的直接构造。它们尚不足以推出完整的引理 3。定理 2 的主入口使用另一条证明。

## 定稿与实现

- 第 1608–1640 行。PathBudget 的 `budget`、`parameter` 处理根尺度及其范围。PathBlock 的 `first_is_endpoint`、`changes_total`、`transition_total`、`transition_support` 处理端点和有理转移列举。节点占左闭右开区间，给定端点的条件转移非负且和为一。
- 第 1640–1714 行。PathTable 的 `fill`、PathPrograms 的 `table`、PathParameters 的 `constructed` 与 `one_sampling_table` 从参数确定性求采样表。条件期望使用精确有理指数矩势函数，替代稿中的二项式尾概率。全部测试、行候选、行数的界分别见 `programs_bound`、`words_bound`、`number_rows`。采样表参数要求 P 至少为 2，采样表大参数条件为 g 至少为 1000。
- PathRecords 的 `segmentLaw` 递推累积分段记录及端口。`E_pool`、`E_bind` 保证记录合并保留期望。PathGenerator 的 `raw`、`generated` 在共同采样表上执行短种子程序，参数 port 指定度 8192 的图。PathLaw 的 `final_total`、PathTrace 的 `decode_trail`、PathCells 的 `Trail.run_cost`、PathLengths 的 `raw_length`、PathOrder 的 `padded_subsequence` 证明段总质量、记录可达性、块长度、递归长度与补齐子序列。PathSize 的 `output_path`、`seed_length` 给出输出有序、范围与总位数。
- 第 1728–1758 行。PathRounding、PathRelative 的 `Rounding.column_error` 在两侧对数网格上比较任意单调扫描，使用稍细的网格，步数放宽到 W+1。PathScan、PathReplay、PathReplace 的 `Replay.small`、`exact_replay`、`replace_bound` 以最近发生变化的段、起始端点、字母重放，控制空间至多 1+WQ²。扫描从 W−1 倒数到 0，故生成器的 `drawSegment` 按 i.rev 读列。PathHybrid、PathAllColumns 的 `Replay.hybrid`、`all_columns` 证明替换所有列的双侧误差与较小尾概率界，要求 g 至少为 3000。
- PathDigits 的 `Replay.pack` 为初始地址位、每列行号和同层共享的子种子与整段短种子之间的双射。`first_low`、`pack_high`、`packed_digit` 分别核对解析方式。PathPack 的 `Replay.packed_output`、`packed_cdf`、`generated_column_tail` 将真实生成器的确定性遍历与概率计算接到列替换结论。若 p 是独立均匀字母下仍使用取整记录、共享游走起点的尾概率，q 是生成器的实际尾概率，已证明 q ≥ p − 2^(-99500(g+1)) min(p,1−p) − 1/P^200。
- Claim 1。PathRead 的 `good_keys`、`good_raw` 处理真实种子分解、合格 k 数量及补齐前读时。PathBranch 与 PathReference 给出按标签条件化的参考遍历，`Reference.history_mass` 处理左右、双访的条件概率，`Reference.read_valid` 处理任意起时下的读时、占用及标签。`actual_prefix` 给出实际记录的精确前缀见证。`right_to_left` 证明给定单个子调用支配时从右往左的合成。PathTilt、PathCorrection 的 `tilt_reset_domination`、`Reference.corrected_domination` 证明给定单块误差后，先倾斜再重置实现尾概率比较。PathLink 的 `Reference.root_compare` 在选中节点的局部支配前提下把真实短种子和参考遍历接起来。
- Claim A.2。PathMoment 的 `geometric_mgf`、`equation16` 与 PathMass 的 `finite_read_mass` 验证几何分布矩母函数、式（16）和条件性质量界。PathRoot 的 `Reference.conditional_mass` 对真实参考遍历显式保留两项前提，即各小标签的支配和期望丢失量不超过 S/80。 当根有限退出且标签至少为 $S/4$ 时，成功读出数与损失之和至少为 $S/4$。这两个事件的交集概率至少为 $1/2-1/4$，故预期成功数至少为 $S/16-S/80\ge S/50$。此处无需独立性。[单独的依赖核查](../evidence/RoutesCheck.log) 确认 `Slots.export_bound` 用到上述两项质量证明。
- Claim 3。PathMeasure 的 `Reference.lawF_support` 对真实参考轨迹的几何加权占用表，证明在 zeta 为正时非负、质量为一并集中在原有格点上。PathEntropy 的 `select_good`、`projection_to_slots` 给出高低概率分解和投影。粗尺度与后续推理另见 Slots 系列模块。

## 尚未闭合的依赖

1. 从条件标签联合律证明同一地址流的逐块分解，并与参考递归逐层对应。
2. 证明分段记录截尾和取整的总变差、独立子种子替换为图游走的误差，合并成式（13）。列替换只处理了式（13）最后一段。
3. 从以上结果无条件推出局部支配，在真实参考遍历上完成总丢失量及熵递归，并把占用分布接到 Slots 中所需的全部前提。
4. 采样表与路径递归现有计数、长度和位数证明。逐位执行时间及全构造的机器级证书尚未给出。


## 主定理与直接构造

- T2.Paper 的 FinalT2.Paper.threshold 已编译。程序直接从单个公式输出矩阵或经无合法标签分支拒绝，要求对实际生成器证明 Export.RawProgram 和 Paper.Occupancy 两件事。二者没有在这个入口中消除。[审计程序](../checks/Audit.in) 还检查了最终 paperStatement 的证明图，确认不依赖这两个输入和 Paper.threshold。不能据此声称定稿附录 A 的每个断言已经全部形式化。

[证明依赖](../evidence/RoutesCheck.log)单独列出定理 2、推论 2 与附录 A.2 所用的入口。
