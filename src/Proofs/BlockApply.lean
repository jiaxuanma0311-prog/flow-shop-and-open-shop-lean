import BlockSign

/-! The external signing theorem is explicit. Its bound applies
    to the coefficients of the rational matrix before clearing the
    common denominator. -/
namespace FlowShop.Multiscale
open Finset FlowShop.Windows
noncomputable section

def Signing : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (M : I → J → ℚ),
    (∀ j, ∑ i, (M i j)^2 ≤ 1) →
    ∃ z : J → Bool, ∀ i, |∑ j, Paths.bit (z j) * M i j| ≤ 99

theorem label_lt {I : Type} [Fintype I] (w s : I → ℕ) (d R : ℕ) (i : I) :
    greedy w s d R i < Fintype.card I := by
  have h (v : ℕ → ℕ) (T n : ℕ) : (Greedy.scan v T n).1 ≤ n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Greedy.scan]; split <;> omega
  exact lt_of_le_of_lt (h (Greedy.vector w s) (Batching.threshold d*R)
    ((Greedy.enumeration s).symm i).val) ((Greedy.enumeration s).symm i).isLt

theorem discrepancy_sum {I : Type} [Fintype I] (w s : I → ℕ) (σ : I → Bool)
    (d R a : ℕ) :
    discrepancy w s σ d R a =
      ∑ i, Paths.bit (σ i) *
        (if greedy w s d R i = a then (w i:ℚ)/R * wt d else 0) := by
  unfold discrepancy fiber
  simp only [sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    ← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases e : greedy w s d R i = a
  · cases h : σ i <;> simp [e,side,h,Paths.bit,wt,div_eq_mul_inv,mul_inv] <;> ring
  · simp [e]

namespace Paths
variable {J X : Type} [Fintype J] [Fintype X] (p : Paths J X)

def classW (x : X) (k : ℕ) (o : p.Op) :=
  if p.expn o = k then p.w x o.1 o.2.val else 0

abbrev Label := Fin (Fintype.card p.Op + 1)

def rows (L : ℕ) (s : p.Op → ℕ) (x : X) (o : p.Op) : p.Label :=
  ⟨greedy (p.classW x (p.expn o)) s (L-p.expn o) p.R o,
    Nat.lt_succ_of_lt (label_lt _ _ _ _ _)⟩

omit [Fintype X] in
theorem row_entry (L : ℕ) (s : p.Op → ℕ) (k : ℕ) (x : X) (a : p.Label) (o : p.Op) :
    p.marked L (p.rows L s) k x a o =
      if greedy (p.classW x k) s (L-k) p.R o = a.val
      then (p.classW x k o:ℚ)/p.R * wt (L-k) else 0 := by
  by_cases eq : p.expn o = k
  · subst k
    simp only [marked,classW,eq_self_iff_true,true_and,if_true,c]
    have h : (p.rows L s x o = a) ↔ (p.rows L s x o).val = a.val := Fin.ext_iff
    simp only [h]
    rfl
  · simp [marked,eq,classW]

omit [Fintype X] in
theorem matrix_row (L : ℕ) (s : p.Op → ℕ) (z : p.Col L → Bool)
    (k : Fin L) (x : X) (a : p.Label) :
    (∑ u, bit (z u) * p.matrix L (p.rows L s) 0 (k,x,a) u) =
      discrepancy (p.classW x k.val) s (fun o => z (p.group L o)) (L-k.val) p.R a.val := by
  rw [signed,discrepancy_sum]
  simp_rw [row_entry]

end Paths

namespace Paths

variable {J X : Type} [Fintype J] [Fintype X] (p : Paths J X)

def OneRound (L : ℕ) (s : p.Op → ℕ) (z : p.Col L → Bool) :=
  ∀ k, k < L → ∀ x a, |discrepancy (p.classW x k) s
    (fun o => z (p.group L o)) (L-k) p.R a| ≤ 99

omit [Fintype X] in
theorem one_round {L : ℕ} (s : p.Op → ℕ) (z : p.Col L → Bool)
    (signed : ∀ r, |∑ u, bit (z u) * p.matrix L (p.rows L s) 0 r u| ≤ 99) :
    p.OneRound L s z := by
  intro k hk x a
  by_cases h : a < Fintype.card p.Op + 1
  · have t := signed (⟨k,hk⟩,x,⟨a,h⟩)
    rw [matrix_row] at t
    exact t
  · rw [discrepancy_sum]
    have eq (i : p.Op) : greedy (p.classW x k) s (L-k) p.R i ≠ a :=
      fun e => h (e ▸ Nat.lt_succ_of_lt (label_lt _ _ _ _ i))
    simp [eq]

theorem signing (ok : p.Valid) (li : Signing) (L : ℕ) (s : p.Op → ℕ) :
    ∃ z, p.OneRound L s z := by
  obtain ⟨z,h⟩ := li _ _ (p.matrix L (p.rows L s) 0) (p.matrix_norm ok _ _ _)
  exact ⟨z, p.one_round s z h⟩

def flags (f : Signs (J:=J)) (L : ℕ) (u : p.Col L) := f u.1 L u.2.val

def Good (f : Signs (J:=J)) (L : ℕ) :=
  p.OneRound L (p.clk f L) (p.flags f L)

omit [Fintype X] in
/-- Causality permits a new simultaneous signing at each level:
    lower-level bits are still arbitrary and cannot change the rows
    or the signs that were fixed earlier. -/
theorem cascade
    (choose : ∀ L, 0 < L → L ≤ p.H → ∀ s, ∃ z, p.OneRound L s z) :
    ∃ f, ∀ L, 0 < L → L ≤ p.H → p.Good f L := by
  have aux (n : ℕ) (hn : n ≤ p.H) :
      ∃ f, ∀ L, p.H-n < L → L ≤ p.H → p.Good f L := by
    induction n with
    | zero => exact ⟨fun _ _ _ => false,fun L lo hi => by omega⟩
    | succ n ih =>
      obtain ⟨f,past⟩ := ih (by omega)
      let j := p.H-n
      obtain ⟨z,hz⟩ := choose j (by unfold j; omega) (by unfold j; omega) (p.clk f j)
      let g : Signs (J:=J) := fun a L b =>
        if L = j then
          if hb : b < columns (p.e a) j (p.n a) then z ⟨a,⟨b,hb⟩⟩ else false
        else f a L b
      refine ⟨g,?_⟩
      intro L low high
      have le : j ≤ L := by unfold j; omega
      have same : p.clk g L = p.clk f L := by
        funext o
        exact causal (fun k hk _ b => by simp [g,show k ≠ j by omega]) _ _
      rw [Good,same]
      rcases le.eq_or_lt with eq | lt
      · subst L
        have hflags : p.flags g j = z := by
          funext u
          simp [flags,g,u.2.isLt]
        rw [hflags]
        exact hz
      · have hflags : p.flags g L = p.flags f L := by
          funext u
          simp [flags,g,show L ≠ j by omega]
        rw [hflags]
        exact past L lt high
  simpa using aux p.H (le_refl _)

end Paths

end
end FlowShop.Multiscale
