import JointPoint

namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Records Finset
open FlowShop.Entropy (h)
noncomputable section
variable {T : ℕ} {Y : Type} (a : Sample Y T) (d : ℕ) (w : Word)

/-- The fixed coarse observation only distinguishes the initial instant,
    a finite positive time, and the absorbing time. -/
def ent := ∑ i, - h (groupedLaw a d w (group T) i)

theorem ent_nn : 0 ≤ ent a d w := by
  apply sum_nonneg
  intro i hi
  have lo := group_pos a d w (group T) i
  have up : groupedLaw a d w (group T) i ≤ 1 :=
    (single_le_sum (fun j _ => group_pos a d w (group T) j) hi).trans_eq
      (group_total a d w (group T))
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos lo (Real.log_nonpos lo up))

private theorem atom_bound {x : ℝ} (hx : 0 ≤ x) : -h x ≤ 1 := by
  have b := FlowShop.Entropy.tangent hx (by norm_num : (0:ℝ) < 1)
  rw [Real.log_one,mul_zero] at b
  linarith

private def three (T : ℕ) : Finset (Clock T) :=
  {⟨0,by omega⟩,⟨1,by omega⟩,Fin.last (T+1)}

private theorem only_three (i : Clock T) : group T i ∈ three T := by
  have lt : i.val < T+2 := i.isLt
  have size : T < 2^T := Nat.lt_two_pow_self
  by_cases e : i.val = 0 ∨ i.val = T+1
  · simp only [three,group,if_pos e,mem_insert,mem_singleton]
    rcases e with e|e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Or.inr (Fin.ext e))
  have s : (i.val-1)/2^T = 0 := Nat.div_eq_of_lt (by omega)
  simp only [three,group,if_neg e,mem_insert,mem_singleton]
  exact Or.inr (Or.inl (Fin.ext (by simp [s])))

theorem ent_le : ent a d w ≤ 3 := by
  have empty (i : Clock T) (hi : i ∉ three T) :
      groupedLaw a d w (group T) i = 0 := by
    have ne (t : Clock T) : group T t ≠ i := fun eq => hi (eq ▸ only_three t)
    simp [groupedLaw,ind,ne,Law.constE]
  have card : (three T).card ≤ 3 := by
    unfold three
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  unfold ent
  rw [← sum_subset (subset_univ (three T)) (fun i _ hi => by simp [empty i hi,h])]
  refine (sum_le_sum (fun i _ => atom_bound (group_pos a d w (group T) i))).trans ?_
  simpa using (show ((three T).card:ℝ) ≤ 3 by exact_mod_cast card)

private theorem fork_split (x y : ℝ) :
    fork x y = 2*(-h ((x+y)/2)) - (-h x + -h y) := by
  rw [div_eq_mul_inv,scaled_h]
  unfold fork h
  rw [Real.log_inv]
  ring

theorem info_ent :
    info a d w (group T) = ent a (d+1) w -
      (ent a d (w++[false]) + ent a d (w++[true]))/2 := by
  have next (i : Clock T) :
      groupedLaw a (d+1) w (group T) i =
        (groupedLaw a d (w++[false]) (group T) i +
          groupedLaw a d (w++[true]) (group T) i)/2 := by
    rw [groupedLaw,uniform,fairE]
    rfl
  simp only [info,ent,fork_split,next,sum_sub_distrib,sum_add_distrib,← mul_sum]
  ring

theorem info_nn (q : Bin T) : 0 ≤ info a d w q := by
  exact div_nonneg (sum_nonneg (fun i _ =>
    fork_nn (group_pos a d (w++[false]) q i) (group_pos a d (w++[true]) q i)))
    (by norm_num)

private theorem chi_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    χ x y ≤ |x-y| := by
  rcases (add_nonneg hx hy).eq_or_lt with e|e
  · rw [χ,← e,div_zero]
    exact abs_nonneg _
  rw [χ,div_le_iff₀ e,← sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

theorem info_le (q : Bin T) :
    info a d w q ≤ (∑ i, |marked (retained a) d (w++[false]) q i -
      marked (retained a) d (w++[true]) q i|)/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro i _
  have l := group_pos a d (w++[false]) q i
  have r := group_pos a d (w++[true]) q i
  exact (fork_high l r).trans (by simpa only [groupedLaw,output_group] using chi_abs l r)

end
end FlowShop.CurrentPaths.Joint.Cross
#print axioms FlowShop.CurrentPaths.Joint.Cross.info_ent
#print axioms FlowShop.CurrentPaths.Joint.Cross.ent_le
#print axioms FlowShop.CurrentPaths.Joint.Cross.info_le
