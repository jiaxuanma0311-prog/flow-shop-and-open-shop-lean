# Shop Scheduling

**车间调度的近似界与 Lean 4 验证**

[中文稿](manuscript/shop.pdf) · [英文稿](manuscript/shop-en.pdf) · [English](README.md) · [LaTeX 与文献库](manuscript/) · [Lean 定理声明](checks/Results.lean)

## 主要结果

| 编号 | 模型 | 类型 | 此前结果 → 我们的结果 |
|:---|:---|:---|:---|
| [定理 1](src/T1/Final.lean) | Acyclic Job Shop（无回访作业车间） | 上界 | $O\left(\left(\frac{\log m}{\log\log m}\right)^2\right)$ [\[GPSS01\]](https://doi.org/10.1137/S0895480199326104) → $O(\log m)$ |
| [定理 2](src/T2/Main.lean) | $F\Vert C_{\max}$ | 下界 | 无常数近似 [\[MS11\]](https://doi.org/10.1145/2027216.2027218) → $\Omega(\log m)$ |
| [定理 3](src/JobShop/Main.lean) | $J\Vert C_{\max}$ | 下界 | 无常数近似 [\[MS11\]](https://doi.org/10.1145/2027216.2027218) → $m$（SH 假设下） |
| [定理 4](src/T4/Gap.lean) | $O\Vert C_{\max}$ | 下界 | $5/4$ [\[WHH97\]](https://doi.org/10.1287/opre.45.2.288) → $4/3$ |

- **定理 2**　即使 $p_{ij}\ge 1$，$\Omega(\log m)$ 下界仍成立。此前由 [Williamson 等人的构造](https://doi.org/10.1287/opre.45.2.288)可得这一情形的 $5/4$ 下界。
- **定理 3**　此前的无常数近似下界允许 $m$ 随输入增长。本文的下界对每个固定的 $m\ge 2$ 成立，两机时为 $2$。[Mastrolilli 和 Svensson 的定理 1.5](https://theory.epfl.ch/osven/Ola%20Svensson_publications/JACM11.pdf#page=6) 表明，除非 $\mathrm{NP}\subseteq\mathrm{DTIME}(L^{O(\log L)})$，两机情形不存在 PTAS，其中 $L$ 为输入长度。

**SH**（Satisfiability Hypothesis，可满足性假设）断言，对任意常数 $\varepsilon>0$，不存在时间为 $2^{O(N^{1-\varepsilon})}$ 的确定性 3-SAT 算法，其中 $N$ 为变量数与子句数之和。[MBD26，引理 2.1](https://arxiv.org/pdf/2611.02650#page=5)

定理 2 和定理 4 的不可近似下界仅假设 $\mathrm{P}\ne\mathrm{NP}$。

## Lean 4 验证

四条定理和两条推论均在[相应前提](evidence/Results.log)下有 Lean 证明。定理 2 的 Lean 主证明与论文的直接归约采用不同路线。定理 3 保留统一运行时间前提。具体范围见下方说明。

联合审计覆盖 1,215 个项目模块和 20,829 条定理声明（含自动生成项）。独立内核重放了 32,368 条安全声明，含定义等声明。[源码校验值](sources.sha256)和[论文校验值](manuscript.sha256)分别对应 Lean 输入和五份论文文件。

<details>
<summary>四条定理和两条推论的 Lean 入口</summary>

| 论文 | 结果 | Lean 入口 | 前提与核验说明 |
|---|---|---|---|
| 定理 1，第 2 节 | 无回访作业车间的确定性 $O(\log m)$ 近似，$O((nm)^{4.372})$ 次基本运算 | [FinalT1.theorem1](src/T1/Final.lean) 和 [FinalT1.complete](src/T1/Complete.lean) | [Li 的赋号定理](docs/T1.md)、[计算模型与费用](docs/COST.md) |
| 推论 1，第 4.1 节 | 修改算法得到同一排程，工期 $O(B\min\{h,\log(r+2)\})$ | [FinalT1.corollary1](src/T1/Final.lean) | 与定理 1 共用计费和可行性证明 |
| 定理 2，第 3 节 | $P\ne NP$ 下严格正整数工时的流水车间 $\Omega(\log m)$ 下界，每机仅一道非单位工序 | [FinalT2.paperStatement](src/T2/Main.lean) | [模型、文献输入和参数](docs/T2.md)，[投影游戏](docs/GameNotes.md) |
| 推论 2，第 4.2 节 | 同族实例上分别关于 $h$ 和 $\log(r+2)$ 的下界 | [FinalT2.paperStatement](src/T2/Main.lean)，另见 [FinalT2.Results.corollary2](src/T2/Results.lean) | 同一实例上三个参数的量词见主入口 |
| 定理 3，第 5 节 | 固定 $m\ge2$ 和 $0<\varepsilon<m-1$，SH 下排除允许回访的 $(m-\varepsilon)$ 近似 | [JS.theorem3](src/JobShop/Main.lean) | [SH、PCP 和执行条件](docs/T3.md) |
| 定理 4，第 6 节 | 开放车间最优工期恰为 6 和恰为 8 的区分问题及 $4/3$ 下界 | [FinalT4.theorem4](src/T4/Gap.lean) 和 [FinalT4.theorem4_full](src/T4/Final.lean) | [普通 3SAT、计算模型和分离假设](docs/T4.md) |

</details>

## 如何理解验证范围

- [公共模型](src/ShopModel/)和[模型之间的对应](src/PaperLink/)处理整数工时、实数开工时间、工序顺序、最优值与近似比。定理 1 的计费依赖明确的 RAM 操作模型。外部定理的形式和参数在各章说明里列出。
- **定理 2 与推论 2** 的总入口采用分情形证明及确定性选表。第 3.2 节的共同选择估计、[第 3.3 节的单位工序排程](src/T2/SchedGrid.lean)和[第 3.4 节的实函数分解](src/PaperLink/OrthogonalSpan.lean)分别有核验入口。[依赖检查](evidence/RoutesCheck.log)列出了共同选择和排程被调用的位置。附录 A.2 的[有限读出质量界](src/T2/PathMass.lean)在给定支配和期望损失界下成立。直接归约的 [Paper.threshold](src/T2/Paper.lean) 仍需 `Export.RawProgram` 和 `Paper.Occupancy`。主定理不依赖这两个条件。附录 A 的直接构造尚未逐步闭合，详见[路径](docs/Path.md)和[槽表](docs/Slots.md)。
- **定理 3** 包括[排列枚举](src/JobShop/Greedy.lean)、[精确计数](src/ExactCount.lean)和[同标记重叠界](src/JobShop/Equal.lean)。两种附加限制分别成立。最终定理显式接受 [JS.Evaluation](src/JobShop/Thm03.lean)，即归约、一次近似算法调用和阈值比较能由同一确定性程序执行，所需时间为已证工作量的多项式。底层程序模拟尚未形式化。
- **定理 4** 的间隙证明验证方阵、各行列负载均为 6、每行列至多四个正项以及 6 和 8 两个精确最优值。在普通 3SAT 的 NP 完全性和所列计算模型下得到区分困难性。在 $P\ne NP$ 下排除每个固定 $1\le\rho<4/3$ 的确定性多项式时间近似算法。

## 复现

解压后在与本文件同级的目录打开终端。分发包只含项目源码、稿件和证据，外部依赖需使用 Lean 4.19.0 与相应的 Mathlib。需要 Python 3.10 或更高版本。只核对文件与导入关系可运行下列命令，无需安装 Lean。

~~~console
python verify.py --check
~~~

如已用 elan 管理 Lean 且本机有 Git，可按下面的顺序准备依赖并复编。第一次获取 Mathlib 需要联网。已有对应版本的离线库时，可以直接将外部库设为 `LEAN_PATH`，用 `python verify.py --lean <Lean可执行文件路径> --jobs 2` 运行。

~~~console
lake update
lake exe cache get
lake env python verify.py --jobs 2
~~~

首次运行从源码生成项目编译对象，后续运行按源码、导入依赖、Lean 版本及对象哈希复用本地缓存。要忽略对象缓存，可在最后一条命令后加 `--fresh`。若切换 Mathlib 安装，建议使用这个选项。`--work` 可指定独立的输出目录。`verify.py` 直接调用 Lean 完成项目编译，Lake 负责提供依赖环境。

复编输出保存在 `.verify/`。脚本最后检查项目定理的传递公理，执行模型、正交分解、计数与排程的专项检查，再把安全声明交给仅载入外部库的新内核环境重放。成功时末行是 `Verification complete.`。

## 本次核验记录

本次归档复用了 1,054 个已通过源码、传递依赖及对象摘要校验的定理 2 模块，另在归档目录内编译 161 个模块。[模块来源](evidence/provenance.tsv)列出逐个文件的 SHA256 与来源。[最后一轮编译](evidence/build.log)也复用了本次归档前一轮编译通过的对象。[审计日志](evidence/Audit.log)给出入口类型、传递公理及依赖检查。[内核重放](evidence/Kernel.log)记录新的内核环境重新检查的声明。项目定理使用的基础公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。文献结果、计算模型和复杂性假设作为定理参数出现，读者可直接在声明类型中核对。

源码按 Lean 模块路径保存。`src/Proofs/` 是 929 个基础模块的导入根，其余模块的导入根是 `src/`。含有相同文件名的不同命名空间应保持现有目录结构。完整校验清单见 [SHA256SUMS](SHA256SUMS)。
