import T1.Run
namespace FinalT1.Shop
open Finset
noncomputable section
variable (s : Shop) (v : Bool) (li : Li)

theorem per_mass (m a : ℕ) (ha : a ≤ s.q) (u : ℤ) :
    (∑ i, if s.x v li a i / 2^a = u then
        (if s.mac i.val = m ∧ s.e v i = a then s.c v i else 0) else 0) ≤ 14257 := by
  let c (i : s.Op) := if s.mac i.val = m ∧ s.e v i = a then s.c v i else 0
  let y := fun d => s.x v li (d+a)
  let move := fun d => s.plus v li (d+a)
  have nn (i : s.Op) : 0 ≤ c i := by unfold c; split; exact (s.c_pos v i).le; exact le_rfl
  have total : ∑ i, c i ≤ 2^(s.q-a) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
    rw [←pow_add, Nat.add_sub_of_le ha, mul_sum]
    have g := s.scaled v m
    unfold machines at g
    rw [sum_filter] at g
    have high : (s.m:ℝ) ≤ 2^s.q := by
      exact_mod_cast ((Nat.le_pow_clog (by decide : 1 < 2) s.m).trans
        (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 s.m ≤ s.q by unfold q; omega)))
    apply le_trans _ (g.trans high)
    apply sum_le_sum
    intro i _
    unfold c
    by_cases sel : s.mac i.val = m ∧ s.e v i = a
    · simp [sel,sel.1,sel.2]
    · rw [if_neg sel,mul_zero]
      split
      · exact mul_nonneg (by positivity) (s.c_pos v i).le
      · exact le_rfl
  have bound : ∀ d < s.q-a, SignedRows c (y (d+1)) (move d) (2^a) d := by
    intro d _
    have h := s.signed_cell v li m a (d+a) (by omega)
    rw [Nat.add_sub_cancel] at h
    unfold y
    rw [show d+1+a = d+a+1 by omega]
    exact h
  have motion : ∀ d < s.q-a, y d = shift (y (d+1)) (move d) (2^d*2^a) := by
    intro d hd
    unfold y
    rw [show d+1+a = d+a+1 by omega,← pow_add]
    exact s.step_eq v li (d+a) (by omega)
  have out := row_to_batch (by positivity : 0 < (2:ℤ)^a) (s.q-a) nn total bound motion u
  simpa only [y,zero_add] using out

def group (m u a : ℕ) :=
  (s.machines m).filter (fun i => s.z v li i = u ∧ s.e v i = a)

theorem coeff_bound (m u a : ℕ) :
    (∑ i ∈ s.group v li m u a, s.c v i) ≤ 14257 := by
  by_cases ha : a ≤ s.q
  · apply le_trans _ (s.per_mass v li m a ha ((u / 2^a:ℕ):ℤ))
    unfold group machines
    rw [filter_filter,sum_filter]
    apply sum_le_sum
    intro i _
    split
    next h =>
      obtain ⟨hm,hu,he⟩ := h
      have eq : s.x v li a i / 2^a = ((u / 2^a:ℕ):ℤ) := by
        rw [← hu,z,label,he,Nat.mul_div_cancel _ (by positivity)]
        rw [Int.natCast_ediv,Int.toNat_of_nonneg (s.x_nonneg v li a ha i)]
        norm_cast
      simp [eq,hm,he]
    next =>
      split_ifs <;> first | exact le_rfl | exact (s.c_pos v i).le
  · have empty : s.group v li m u a = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨i,hi⟩
      have := (mem_filter.mp hi).2.2
      have := s.lt_q v i
      omega
    simp [empty]

theorem batch (m u a : ℕ) :
    (∑ i ∈ s.group v li m u a, s.p i.val) * s.m ≤ 14257*s.B*2^a := by
  have t : (∑ i ∈ s.group v li m u a, (s.p i.val : ℝ)) * s.m ≤ 14257 * s.B * (2:ℝ)^a := by
    rw [sum_mul]
    calc
      _ = (s.B:ℝ)*2^a * ∑ i ∈ s.group v li m u a, s.c v i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [s.c_units,(mem_filter.mp hi).2.2]
      _ ≤ (s.B:ℝ)*2^a*14257 := mul_le_mul_of_nonneg_left (s.coeff_bound v li m u a) (by positivity)
      _ = _ := by ring
  exact_mod_cast t

end
end FinalT1.Shop
