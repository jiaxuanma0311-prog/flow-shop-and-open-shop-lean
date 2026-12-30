# Shop Scheduling

**Tight approximability bounds for job-shop and flow-shop scheduling and a 4/3 lower bound for open-shop scheduling**

[Paper (PDF)](manuscript/shop.pdf) · [LaTeX](manuscript/shop.tex) · [Bibliography](manuscript/shop.bib) · [Lean statements](checks/Results.lean) · [Run the verification](#run-the-verification)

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

The [formal statements](checks/Results.lean) cover four theorems and two corollaries. Their types list the external results and computational assumptions used in each proof.

- **Theorem 2 and Corollary 2.** [The main proof](src/T2/Main.lean) uses a case split and deterministic table selection. The paper gives a direct reduction. Its [separate Lean formulation](src/T2/Paper.lean) assumes `Export.RawProgram` and `Paper.Occupancy`, so the verification does not cover every step of Appendix A.
- **Theorem 3.** Lean verifies the reduction, the gap and the work bound. The [evaluation hypothesis](src/JobShop/Thm03.lean) assumes a uniform deterministic implementation with polynomial overhead, including the call to the approximation algorithm.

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

## Run the verification

Install Git, elan and Python 3.10 or later. The repository pins Lean and Mathlib to v4.19.0. Run these commands from the repository root.

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2 --fresh
```

The last command builds all 1,215 project modules, runs the [axiom audit](checks/Audit.in) and [supplementary checks](checks/), and [replays the safe declarations](checks/Replay.lean) in a fresh Lean kernel environment. The audit permits only `propext`, `Classical.choice` and `Quot.sound` as logical axioms. A successful run ends with `Verification complete.`

Logs and compiled objects go to `.verify/`. Omit `--fresh` to reuse matching local objects. Use `--work DIR` to change the output directory. For a quick check of the source inventory, imports and audit files without running Lean, use `python verify.py --check`.
