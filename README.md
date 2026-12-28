# A Θ(log m) Approximation Threshold for Flow Shops and a 4/3 Lower Bound for Open Shops

Lean 4 proofs for the paper by Jiaxuan Ma, Mengyuan Hu, Yong Chen and An Zhang.

[Paper (PDF)](manuscript/flow-shop-en.pdf) · [LaTeX source](manuscript/flow-shop-en.tex) · [Verification log](verification.log)

Start with [the main theorem](Proofs/PadFinal.lean) and [the five conclusions](Proofs/PadFive.lean). The declaration `SharpFlow.Paper.verified` combines the two algorithms, a common constant for the three flow shop lower bounds and the open shop gap and ratio. It takes the standard computational model, results from the literature and P ≠ NP as hypotheses. [Assumptions](ASSUMPTIONS.md) lists their roles. [中文版](README.zh-CN.md)

The formalization covers the approximation guarantees and hardness reductions. For the two upper bounds, Lean bounds the cost assigned to each phase of the algorithm. The paper explains how the elementary operations in the implementation are charged to those phases.

## Reproduce the checks

Use Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan). Lean and Mathlib are pinned to 4.19.0. From this directory run

```sh
lake update
lake exe cache get
lake env python3 verify.py --jobs 2
```

On Windows use `lake env python verify.py --jobs 2`. For a local Lean installation with the matching compiled dependencies already on LEAN_PATH, run `python3 verify.py --lean /path/to/lean --jobs 2`. The module names are flat. The Python verifier sets up their search path, checks the SHA-256 manifest, compiles in dependency order, treats warnings as errors and runs [Audit.lean](Audit.lean). A fresh build uses a temporary directory. On a memory-constrained machine choose `--jobs 1`.

For repeat checks under an unchanged toolchain and external library, `--resume` keeps local build products and checks hashes of the sources, transitive imports and compiled objects. The distributed sources contain no precompiled objects. [The recorded log](verification.log) uses the incremental mode with the local Mathlib library.

## Proof map

| Statement | Main files | Result |
| --- | --- | --- |
| Theorem 1 | [CurrentCostCertified](Proofs/CurrentCostCertified.lean), [CurrentCostMaterial](Proofs/CurrentCostMaterial.lean) | Deterministic integral flow shop schedule of length O(B log m), O((nm)^4.372) under the phase cost model. |
| Corollary 1 | [CurrentCostCertified](Proofs/CurrentCostCertified.lean), [TerminalOpt](Proofs/TerminalOpt.lean) | One schedule for both h and log(r+2), with the same cost exponent. |
| Theorem 2 | [PadFinal](Proofs/PadFinal.lean), [TailParamsExplicit](Proofs/TailParamsExplicit.lean) | For arbitrarily large m the ratio exceeds c log m, even with positive bounded processing times and one nonunit operation per machine. |
| Corollary 2 | [TailParamsCore](Proofs/TailParamsCore.lean), [TailParamsSelect](Proofs/TailParamsSelect.lean), [TailParamsMain](Proofs/TailParamsMain.lean) | The same construction gives arbitrarily large values of h and log(r+2) separately. |
| Theorem 3 | [CurrentCostOpenClosed](Proofs/CurrentCostOpenClosed.lean), [TailParamsOpenSparse](Proofs/TailParamsOpenSparse.lean) | NP-hardness of separating OPT = 6 from OPT = 8 under the full load and sparsity restrictions. No fixed polynomial-time ratio below 4/3 unless P = NP. |

## Following the flow shop reduction

* [JointAppendixComplete](Proofs/JointAppendixComplete.lean) and [JointGeneral](Proofs/JointGeneral.lean) cover the joint traversal, surviving mass and the average entropy estimate. [JointPathFamily](Proofs/JointPathFamily.lean) gives the increasing paths. [PathPolyFinish](Proofs/PathPolyFinish.lean) implements the path generator.
* [GamePolyExec](Proofs/GamePolyExec.lean) supplies the single-row update and iterates the game construction. [OrbitPolyMain](Proofs/OrbitPolyMain.lean) builds the gates and the processing matrix. It includes the handling of invalid guesses and calls the assumed approximation algorithm only after checking the promise.
* [PadSATPacked](Proofs/PadSATPacked.lean), [PadEnumerate](Proofs/PadEnumerate.lean) and [PadCollapse](Proofs/PadCollapse.lean) give the first search. The verifier checks a whole assignment even after an incorrect guess. [PadLift](Proofs/PadLift.lean) lifts deterministic quasipolynomial time through one bounded existential quantifier by padding. [PadFind](Proofs/PadFind.lean) extracts a good table one bit at a time. [PadEliminate](Proofs/PadEliminate.lean) then gives a uniform polynomial-time decider. The proof does not use a general assertion that SAT in QP implies P = NP.
* [PadThreshold](Proofs/PadThreshold.lean) applies this argument to actual scheduling requests. [PadFinal](Proofs/PadFinal.lean) supplies the internal program obligations. Auxiliary lemmas with conditional conclusions remain available for inspecting intermediate steps.

The audit checks project declarations and the transitive axioms of the proofs. Hypotheses of the main theorem remain explicit. The audit cannot decide whether the cited external results have been interpreted correctly. See the assumptions file before using the theorem.
