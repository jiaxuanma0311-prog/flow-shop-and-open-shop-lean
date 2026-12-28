import RoutePorts

namespace SharpFlow.Tests.Ports
open Finset FlowShop.Walk
open scoped Classical
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {d : ℕ}

structure Regular (A : X → X → ℕ) (d : ℕ) : Prop where
  rows : ∀ i, ∑ j, A i j = d
  cols : ∀ j, ∑ i, A i j = d

theorem perm {A : X → X → ℕ} (h : Regular A d) (pos : 0 < d) :
    ∃ p : Equiv.Perm X, ∀ i, 0 < A i (p i) := by
  let N := fun i => univ.filter (fun j => 0 < A i j)
  have big (s : Finset X) (_ : s ⊆ univ) : s.card ≤ (s.biUnion N).card := by
    let V := s.biUnion N
    have eq (i) (hi : i ∈ s) : ∑ j ∈ V, A i j = d := by
      rw [←h.rows i]
      apply sum_subset (subset_univ _)
      intro j _ outside
      by_contra! nonzero
      exact outside (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero nonzero⟩⟩)
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _ ∈ s, d := by simp
      _ = ∑ i ∈ s, ∑ j ∈ V, A i j := sum_congr rfl fun i hi => (eq _ hi).symm
      _ = ∑ j ∈ V, ∑ i ∈ s, A i j := sum_comm
      _ ≤ ∑ j ∈ V, ∑ i, A i j := sum_le_sum fun _ _ =>
        sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp [h.cols,V]
  obtain ⟨f,hf,inj⟩ := hall univ N big
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun _ _ e =>
    inj (mem_univ _) (mem_univ _) e,rfl⟩
  exact ⟨Equiv.ofBijective _ bij,fun i => (mem_filter.mp (hf i (mem_univ i))).2⟩

theorem decompose {A : X → X → ℕ} (h : Regular A d) :
    ∃ p : Fin d → Equiv.Perm X, ∀ i j, A i j = ∑ k, if p k i = j then 1 else 0 := by
  induction d generalizing A with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    intro i j
    have le := single_le_sum (s:=univ) (f:=A i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [h.rows] at le
    simp [Nat.eq_zero_of_le_zero le]
  | succ d ih =>
    obtain ⟨p,hp⟩ := perm h (by omega)
    let B := fun i j => A i j - if p i = j then 1 else 0
    have sub (i j) : A i j = B i j + if p i = j then 1 else 0 := by
      unfold B
      symm
      apply Nat.sub_add_cancel
      split
      · subst j; exact hp _
      exact Nat.zero_le _
    have regular : Regular B d := by
      constructor
      · intro i
        have z := h.rows i
        simp_rw [sub i,sum_add_distrib] at z
        simpa using z
      · intro j
        have z := h.cols j
        have r (i) : p i = j ↔ i = p.symm j := p.apply_eq_iff_eq_symm_apply
        simp_rw [fun i => sub i j,sum_add_distrib,r] at z
        simpa using z
    obtain ⟨q,hq⟩ := ih regular
    refine ⟨Fin.cons p q,?_⟩
    intro i j
    rw [sub,hq,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,add_comm]

end
end SharpFlow.Tests.Ports

