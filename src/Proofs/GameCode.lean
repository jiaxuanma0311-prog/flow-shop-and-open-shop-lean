import GameDecoder
import Mathlib.Algebra.Polynomial.Roots

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {Z R S K : Type} [Fintype Z] [Nonempty Z] [Fintype R] [Nonempty R] [Fintype S]

omit [Nonempty Z] [Nonempty R] in
theorem avg_flip (f : Z → R → ℝ) :
    avg (fun z => avg (f z)) = avg (fun r => avg (fun z => f z r)) := by
  unfold avg
  rw [←Finset.sum_div,←Finset.sum_div,Finset.sum_comm]
  ring

omit [Nonempty Z] in
theorem avg_right (f : Z → ℝ) (c : ℝ) : avg (fun z => f z * c) = avg f * c := by
  simp only [mul_comm _ c,avg_mul]

omit [Nonempty Z] in
theorem avg_sq (f : Z → ℝ) :
    (avg f)^2 = avg (fun x => avg (fun y => f x * f y)) := by
  simp_rw [avg_mul,avg_right,pow_two]

theorem jensen (f : Z → ℝ) : (avg f)^2 ≤ avg (fun z => f z ^2) := by
  have h (z : Z) : 2*avg f*f z - (avg f)^2 ≤ f z ^2 := by nlinarith [sq_nonneg (avg f-f z)]
  have b := avg_mono h
  rw [avg_sub,avg_mul,avg_const] at b
  linarith

omit [Nonempty R] in
theorem disjoint_mixing (step : Z → R → Z) (delta : ℝ) (hd : 0 ≤ delta)
    (spectral : ∀ f : Z → ℝ,
      avg (fun z => avg (fun r => f (step z r)) ^ 2) ≤
        avg f ^ 2 + delta * avg (fun z => f z ^2))
    (F : S → Z → ℝ)
    (hn : ∀ s z, 0 ≤ F s z) (hb : ∀ s z, F s z ^ 2 = F s z)
    (hm : ∀ z, ∑ s, F s z ≤ 1)
    (best : S) (maximal : ∀ s, avg (F s) ≤ avg (F best)) :
    ∑ s, avg (fun z => avg (fun r => F s (step z r)) ^2) ≤ avg (F best) + delta := by
  have nonneg (s : S) : 0 ≤ avg (F s) := (avg_const (U:=Z) 0).symm.le.trans (avg_mono (hn s))
  have total : ∑ s, avg (F s) ≤ 1 := by
    have h := avg_mono hm
    rw [avg_sum,avg_const] at h
    exact h
  refine le_trans ?_ (mul_le_of_le_one_right (add_nonneg (nonneg best) hd) total)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  refine le_trans (spectral (F s)) ?_
  simp_rw [hb]
  rw [add_mul,pow_two]
  exact add_le_add (mul_le_mul_of_nonneg_right (maximal s) (nonneg s)) le_rfl

variable [Field K] [Fintype K] {d : ℕ}

theorem root_bound (a b : Polynomial K) (ne : a ≠ b)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    avg (fun t : K => ind (a.eval t = b.eval t)) ≤ (d:ℝ) / cardR K := by
  have s : (Finset.univ.filter (fun t : K => a.eval t = b.eval t)) ⊆
      (a-b).roots.toFinset := by
    intro t ht
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots (sub_ne_zero.mpr ne),Polynomial.IsRoot,Polynomial.eval_sub]
    exact sub_eq_zero.mpr (Finset.mem_filter.mp ht).2
  have r := (Finset.card_le_card s).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le a b).trans (max_le ha hb))))
  unfold avg ind
  rw [Finset.sum_boole]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr r) (card_pos K).le

namespace Code
variable (code : S → Polynomial K) (valid : Z → Prop) (letter : Z → S)
def target (s : S) (z : Z) := ind (valid z ∧ letter z = s)
def hit (ans : K → K) (z : Z) (t : K) :=
  ind (valid z ∧ (code (letter z)).eval t = ans t)

omit [Nonempty Z] [Fintype Z] in
theorem collision (inj : Function.Injective code) (short : ∀ s, (code s).natDegree ≤ d)
    (ans : K → K) (x y : Z) :
    avg (fun t => hit code valid letter ans x t * hit code valid letter ans y t) ≤
      (d:ℝ) / cardR K + ∑ s, target valid letter s x * target valid letter s y := by
  have nn : 0 ≤ (d:ℝ) / cardR K := div_nonneg (Nat.cast_nonneg _) (card_pos K).le
  have nonneg (s : S) : 0 ≤ target valid letter s x * target valid letter s y :=
    mul_nonneg (ind_nn _) (ind_nn _)
  by_cases h : valid x ∧ valid y ∧ letter x = letter y
  · refine le_trans ?_ (le_add_of_nonneg_left nn)
    refine le_trans ?_ (Finset.single_le_sum (fun s _ => nonneg s) (Finset.mem_univ (letter y)))
    rw [show target valid letter (letter y) x = 1 by simp [target,ind,h.1,h.2.2],
      show target valid letter (letter y) y = 1 by simp [target,ind,h.2.1],one_mul,
      ←avg_const (U:=K) 1]
    exact avg_mono (fun t => le_trans (mul_le_of_le_one_right (ind_nn _) (ind_le _)) (ind_le _))
  · refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => nonneg s))
    by_cases same : letter x = letter y
    · have a (t : K) : hit code valid letter ans x t * hit code valid letter ans y t = 0 := by
        by_cases hx : valid x
        · have hy : ¬valid y := fun hv => h ⟨hx,hv,same⟩
          simp [hit,ind,hy]
        · simp [hit,ind,hx]
      simp_rw [a,avg_const]
      exact nn
    · refine le_trans ?_ (root_bound _ _ (inj.ne same) (short _) (short _))
      apply avg_mono
      intro t
      unfold hit ind
      split
      · rename_i a
        split
        · rename_i b
          simp [a.2.trans b.2.symm]
        · simp; split <;> norm_num
      · simp; split <;> norm_num


omit [Nonempty Z] [Fintype Z] in
theorem local_code (inj : Function.Injective code) (short : ∀ s, (code s).natDegree ≤ d)
    (ans : K → K) (step : R → Z) :
    (avg (fun t => avg (fun r => hit code valid letter ans (step r) t))) ^ 2 ≤
      (d:ℝ) / cardR K + ∑ s, avg (fun r => target valid letter s (step r)) ^ 2 := by
  let h (t : K) (r r' : R) := hit code valid letter ans (step r) t *
    hit code valid letter ans (step r') t
  refine le_trans (jensen _) ?_
  rw [show (fun t => avg (fun r => hit code valid letter ans (step r) t) ^ 2) =
      (fun t => avg (fun r => avg (h t r))) from funext (fun _ => avg_sq _)]
  rw [avg_flip (fun t r => avg (h t r))]
  have flip (r : R) : avg (fun t => avg (h t r)) = avg (fun r' => avg (fun t => h t r r')) :=
    avg_flip (fun t => h t r)
  simp_rw [flip]
  refine le_trans (avg_mono (fun r => avg_mono (fun r' => collision code valid letter inj short
    ans (step r) (step r')))) ?_
  simp_rw [avg_add,avg_const,avg_sum,avg_mul,avg_right,pow_two]
  exact le_rfl

theorem reduction (inj : Function.Injective code) (short : ∀ s, (code s).natDegree ≤ d)
    (ans : Z → K → K) (step : Z → R → Z) (delta : ℝ) (hd : 0 ≤ delta)
    (spectral : ∀ f : Z → ℝ, avg (fun z => avg (fun r => f (step z r)) ^ 2) ≤
        avg f ^ 2 + delta * avg (fun z => f z ^2))
    (best : S) (mx : ∀ s, avg (target valid letter s) ≤ avg (target valid letter best)) :
    (avg (fun z => avg (fun t => avg
      (fun r => hit code valid letter (ans z) (step z r) t)))) ^ 2 ≤
      (d:ℝ) / cardR K + (avg (target valid letter best) + delta) := by
  have f01 (s : S) (z : Z) : target valid letter s z ^2 = target valid letter s z := by
    unfold target ind
    split <;> simp
  have disj (z : Z) : ∑ s, target valid letter s z ≤ 1 := by
    by_cases hz : valid z
    · simp [target,ind,hz]
    · simp [target,ind,hz]
  refine le_trans (jensen _) ?_
  refine le_trans (avg_mono (fun z => local_code code valid letter inj short (ans z) (step z))) ?_
  rw [avg_add,avg_const,avg_sum]
  exact add_le_add le_rfl (disjoint_mixing step delta hd spectral (target valid letter)
    (fun _ _ => ind_nn _) f01 disj best mx)

#print axioms reduction

end Code

end
end FlowShop.Game
