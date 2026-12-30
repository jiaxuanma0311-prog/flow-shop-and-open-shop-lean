# Shop Scheduling

**Tight approximability bounds for job-shop and flow-shop scheduling and a 4/3 lower bound for open-shop scheduling**

[English paper](manuscript/shop.pdf) · [中文稿](manuscript/shop_zh.pdf) · [中文说明](README.zh-CN.md) · [LaTeX and bibliography](manuscript/) · [Lean statements](checks/Results.lean)

## Main results

| Result | Model | Type | Previous bound → Our bound |
|:---|:---|:---|:---|
| [Theorem 1](src/T1/Final.lean) | Acyclic Job Shop | Upper | $O\left(\left(\frac{\log m}{\log\log m}\right)^2\right)$ [\[GPSS01\]](https://doi.org/10.1137/S0895480199326104) → $O(\log m)$ |
| [Theorem 2](src/T2/Main.lean) | $F\Vert C_{\max}$ | Lower | No constant factor [\[MS11\]](https://doi.org/10.1145/2027216.2027218) → $\Omega(\log m)$ |
| [Theorem 3](src/JobShop/Main.lean) | $J\Vert C_{\max}$ | Lower | No constant factor [\[MS11\]](https://doi.org/10.1145/2027216.2027218) → $m$ under SH |
| [Theorem 4](src/T4/Gap.lean) | $O\Vert C_{\max}$ | Lower | $5/4$ [\[WHH97\]](https://doi.org/10.1287/opre.45.2.288) → $4/3$ |

- **Theorem 2.** The $\Omega(\log m)$ lower bound holds even when $p_{ij}\ge 1$. For this case the construction of [Williamson et al.](https://doi.org/10.1287/opre.45.2.288) gives a $5/4$ lower bound.
- **Theorem 3.** The earlier bound allows $m$ to grow. Our bound holds for every fixed $m\ge 2$, giving a lower bound of $2$ for two machines. For that case, [Mastrolilli and Svensson, Theorem 1.5](https://theory.epfl.ch/osven/Ola%20Svensson_publications/JACM11.pdf#page=6) ruled out a PTAS unless $\mathrm{NP}\subseteq\mathrm{DTIME}(L^{O(\log L)})$, where $L$ is the input length.

**SH** (Satisfiability Hypothesis) rules out a deterministic $2^{O(N^{1-\varepsilon})}$-time algorithm for 3-SAT for any fixed $\varepsilon>0$, where $N$ is the number of variables plus the number of clauses. [MBD26, Lemma 2.1](https://arxiv.org/pdf/2611.02650#page=5)

The lower bounds in Theorems 2 and 4 assume only $\mathrm{P}\ne\mathrm{NP}$.

## Lean 4 proofs

The formalization covers four theorems and two corollaries under the assumptions in their [Lean statements](evidence/Results.log). For Theorem 2, the main Lean proof takes a different route from the paper. For Theorem 3, the proof uses a uniform running-time hypothesis. See [Reading the evidence](#reading-the-evidence) for the precise scope.

The joint audit covered 1,215 project modules and 20,829 theorem declarations, including generated declarations. A fresh kernel replay checked 32,368 safe declarations, including definitions. The [source hashes](sources.sha256) identify the Lean inputs. The [manuscript hashes](manuscript.sha256) identify the two PDFs, both LaTeX sources and the shared bibliography.

<details>
<summary>Lean entry points for all four theorems and both corollaries</summary>

| Result | Lean entry | Scope |
|---|---|---|
| Theorem 1 | [FinalT1.theorem1](src/T1/Final.lean), [FinalT1.complete](src/T1/Complete.lean) | Acyclic job-shops, integral schedule, elementary operation bound. The proof uses the stated vector signing theorem and an indexed RAM cost model. |
| Corollary 1 | [FinalT1.corollary1](src/T1/Final.lean) | One schedule for both parameter bounds. |
| Theorem 2 | [FinalT2.paperStatement](src/T2/Main.lean) | Flow-shop lower bound under P ≠ NP, with positive integral processing times and exactly one non-unit operation per machine. |
| Corollary 2 | [FinalT2.paperStatement](src/T2/Main.lean) | The same instances cover the machine count and both additional parameters. |
| Theorem 3 | [JS.theorem3](src/JobShop/Main.lean) | Job-shops with revisits under SH. The two extra restrictions are separate cases. |
| Theorem 4 | [FinalT4.theorem4](src/T4/Gap.lean), [FinalT4.theorem4_full](src/T4/Final.lean) | The exact 6 versus 8 gap, NP-hardness and the approximation lower bound under P ≠ NP. |

</details>

## Reading the evidence

**Theorem 2 and Corollary 2.** The main Lean proof uses a case split and deterministic table selection. The paper uses a direct reduction. Its separate [conditional result](src/T2/Paper.lean) still takes `Export.RawProgram` and `Paper.Occupancy` as inputs. The [dependency audit](evidence/RoutesCheck.log) distinguishes the main proof from the local finite-read argument in Appendix A.2. The archive does not certify the entire direct proof of Appendix A. See [path estimates](docs/Path.md) and [slot estimates](docs/Slots.md).

**Theorem 3.** The [evaluation hypothesis](src/JobShop/Thm03.lean) requires a uniform deterministic implementation of the reduction, including the call to the approximation algorithm, in time polynomial in the verified work bound. The formalization proves the combinatorial construction, correctness, counting and growth estimates. The low-level simulation remains an explicit hypothesis.

[Source guide in Chinese](README.zh-CN.md) lists the imported results, computation models and the scope of the checks. The [axiom audit](evidence/Audit.log) examines transitive logical dependencies. The only allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. Literature results and model assumptions are parameters of theorem statements and should be read in their types.

## Reproduce the checks

Requires Python 3.10+ with the standard library. From the extracted directory run the following for the integrity and import checks alone.

~~~console
python verify.py --check
~~~

For a source build, install Git and elan. The toolchain and Mathlib version are pinned to v4.19.0. The first two commands below download dependencies. The last command builds the project with Lean, audits the declarations and replays the safe declarations in a new kernel environment.

~~~console
lake update
lake exe cache get
lake env python verify.py --jobs 2
~~~

With an existing offline installation, set `LEAN_PATH` to the external Lean libraries and run `python verify.py --lean /path/to/lean --jobs 2`. The verifier supplies both project source roots. No project object files are distributed. The first run builds all modules. Later runs can reuse local objects with matching digests. Pass `--fresh` to ignore that cache, especially after changing Mathlib. Use `--work DIR` to choose a different output directory.

Outputs default to `.verify/`. The final line of a successful run is `Verification complete.`. The release run used the local Lean 4.19.0 and Mathlib installation. It reused 1,054 verified flow-shop objects after checking source, dependency and object hashes. The other 161 modules were compiled for this release. The [module origins](evidence/provenance.tsv) distinguish these cases. The [last build pass](evidence/build.log) also reuses objects from the first pass of this release. [Kernel replay](evidence/Kernel.log) checks the declarations across all 1,215 modules in a fresh environment loaded with external libraries.

The independent checks cover [model translations](evidence/CheckLinks.log), [real orthogonal decomposition](evidence/CheckOrthogonal.log), [permutation counting and overlaps](evidence/CheckCounting.log) and [schedule and read-mass dependencies](evidence/RoutesCheck.log).
