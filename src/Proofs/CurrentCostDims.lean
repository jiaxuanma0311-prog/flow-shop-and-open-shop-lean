import CurrentCostScan
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {s : Shop} {k : ℕ} {I C : Type} [Fintype I] [DecidableEq I]
  [DecidableEq C] (d : Cuts s k I)

def rows {R : Type} [DecidableEq R] (a : Layout I R C) := univ.biUnion a.cells
def cols {R : Type} (a : Layout I R C) := univ.image a.col

omit [DecidableEq I] in
theorem incidence : ∑ i, (d.machines i).card ≤ s.n*s.m := by
  let f := fun i (l : ℕ) => ((d.item i).job,l)
  let g := fun i => (d.machines i).image (f i)
  have sub : univ.biUnion g ⊆ range s.n ×ˢ range s.m := by
    intro z hz
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hz
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_range.mpr (d.source i),mem_range.mpr (d.valid _ _ hl).1⟩
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint g := by
    intro i _ t _ ne
    apply disjoint_left.mpr
    intro z p q
    obtain ⟨l,hl,rfl⟩ := mem_image.mp p
    obtain ⟨l',hl',eq⟩ := mem_image.mp q
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    subst l'
    exact ne (d.unique _ _ _ hl hl' a.symm)
  have z := card_le_card sub
  rw [card_biUnion dis,card_product,card_range,card_range] at z
  simpa only [g,fun i => card_image_of_injective (d.machines i)
    (show Function.Injective (f i) from fun _ _ e => congrArg Prod.snd e)] using z

omit [DecidableEq C] in
theorem row_count (km : k ≤ s.m) (lab : ℕ → I → C) (j) (hj : j < roundsFor k)
    (x : I → ℤ) : (rows (actual (measured d lab) j x)).card ≤ (s.n*s.m)*(j+1) ∧
    (rows (actual (measured d lab) j x)).card ≤ 2*(s.n*s.m)^2 := by
  have b : (rows (actual (measured d lab) j x)).card ≤ (s.n*s.m)*(j+1) := by
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right _ (incidence d))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    simp only [actual,measured]
    split
    · apply card_image_le.trans
      rw [card_product,card_range]
      exact Nat.mul_le_mul_left _ (by omega)
    simp
  refine ⟨b,b.trans ?_⟩
  by_cases hn : 0 < s.n
  · have m : s.m ≤ s.n*s.m := Nat.le_mul_of_pos_left _ hn
    have r := round_bound km
    have p := s.pos
    calc
      _ ≤ (s.n*s.m)*(2*(s.n*s.m)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  simp [show s.n=0 by omega]

variable (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)

abbrev data := measured d (Greedy.plan d hk area).block

omit [DecidableEq I] in
theorem col_count (j : ℕ) :
    (univ.image ((data d hk area).block j)).card ≤
      ∑ a ∈ range s.n, (1 + breaks d j a) := by
  let U := univ.image ((data d hk area).block j)
  let tag := fun b : Fin s.n × Fin (168*k+1) => (b.1.val,b.2.val)
  have inj : Function.Injective tag :=
    fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  let F := fun a => ({a} : Finset ℕ) ×ˢ range (1+breaks d j a)
  have sub : U.image tag ⊆ (range s.n).biUnion F := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    let a := (d.item i).job
    refine mem_biUnion.mpr ⟨a,mem_range.mpr (d.source i),mem_product.mpr
      ⟨mem_singleton.mpr rfl,mem_range.mpr ?_⟩⟩
    change Greedy.assign d j i % (168*k+1) < 1+breaks d j a
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    rw [breaks,scan_exact]
    have le := (monotone_nat_of_le_succ (Greedy.next _ (Greedy.value_bounds d j a)))
      (show (d.item i).lo+1 ≤ s.m from Greedy.left_valid d i)
    rw [Nat.add_comm 1]
    exact Nat.lt_succ_of_le le
  have z := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective _ inj] at z
  simpa [F] using z

omit [DecidableEq I] in
theorem total_cols (km : k ≤ s.m) (hn : 0 < s.n) :
    ∑ j : Fin (roundsFor k), max 1 (univ.image ((data d hk area).block j.val)).card ≤
      160*(s.n*s.m) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => max 1 (univ.image ((data d hk area).block j)).card)]
  have per (j : ℕ) : max 1 (univ.image ((data d hk area).block j)).card ≤
      ∑ a ∈ range s.n, (1 + breaks d j a) := by
    apply max_le _ (col_count d hk area j)
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    omega
  apply (sum_le_sum (s:=range (roundsFor k)) (fun j _ => per j)).trans
  rw [sum_comm]
  have b (a : ℕ) : ∑ j ∈ range (roundsFor k), (1 + breaks d j a) ≤ 160*s.m := by
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
    have := breaks_le d a area
    have := round_bound km
    have := s.pos
    omega
  apply (sum_le_sum (fun i _ => b i)).trans
  rw [sum_const,card_range,smul_eq_mul]
  exact le_of_eq (by ring)

end
end CurrentUpper.Charged

