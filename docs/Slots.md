# Slots — Appendix A

`T2.SlotsPath` compiled with Lean 4.19.0 -j1.  All named checked results print only propext, Classical.choice and Quot.sound.

* `T2.SlotsTable` constructs the padded shifted table at size ⌈J₀ S⌉ with a common uniform law. The comparison law adds the two clock sentinels to the rectangle, which have zero read and table mass. The stronger estimate S ≥ s/5 absorbs the two extra slots in the same factor 12P.
* `T2.SlotsPinsker` proves `binary_pinsker` (namespace FinalT2.Path.Slots) which sharpens the earlier comparison from 4 to 2 by an exponential-moment proof.
* `T2.SlotsForest` uses actual position bits, stopping at the chosen root and zero budget index. `information` shows W/ζ ≤ 4I and I ≤ W/(2ζ).
* `T2.SlotsShift` uses β = 2⁻²⁵ and d₁ = ⌈⌈P^(1/50)⌉^(3/4)⌉. `claim3` directly proves selection of one good k via the two actual orders and the overlap bound for P ≥ 2^200, given (18) and the coarse chi estimate.
* `T2.SlotsWindow.slot_bound` takes the actual geometric reference experiment and `T2.PathMeasure` read counts. It chooses the common table and proves the exact size lower bound.
* `T2.SlotsPath.export_bound` returns the Statement `∀ e, e < P → Window.PathBound ((Export.family H P hp).path e) 1 (Slots.divisor A C) (Export.family H P hp).size P`. It invokes `good_keys`, `root_compare`, `conditional_mass`, `slot_bound`, and handles large tables without these estimates. The residual `Slots.AnalysisAt` conditions are explicitly quantified per good k for the actual construction, namely the local kernel comparison at selected roots, loss ≤ S/80, (18), and the coarse chi estimate. This is a conditional bridge, not an end-to-end proof.

## Additional checked components

* `T2.SlotsHellinger`, `T2.SlotsGrouping`, `T2.SlotsCoarse` prove H² contraction under arbitrary coarsenings, the entropy and ℓ₁ comparisons, and the upper bound on coarse chi with the manuscript's 1/50 mass floor. `from_grouping` uses the actual geometric law, reducing the requested coarse estimate to two explicit sums at the correct dyadic widths.
* `T2.SlotsChi` proves the sharp χ gap, restored child contraction with coefficient 1−σ/16, and mixed-vector bound with 2b and 4σ²/b. `T2.SlotsEdges` gives the weighted tree inequality `forest_flow`. `T2.SlotsMain.from_potential` proves the iteration and absorption yielding (18), given the summed potential and recurrence, terminal remainder, and nonnegative budgets.

The aggregate import is `T2.SlotsMain`. Each file is checked locally with Lean -j1 in FinalLean/T2. No new axioms, sorry, admit or native_decide. The scanner, reference law and root mass are in the separate Path modules.

Not yet proved in these files are (i) Compare and Retain for every required key, (ii) the actual weighted crossing and truncation estimates and replacement of retained entries/exits giving the two input sums of from_grouping, (iii) uniform control of changes in clipped potential, the terminal term, and the weighted recurrence giving the inputs of from_potential. Consequently AnalysisAt has not been discharged and export_bound is conditional. No mathematical counterexample was inferred from these gaps.
