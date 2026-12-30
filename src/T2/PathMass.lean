import T2.PathTilt
namespace FinalT2.Path
open FlowShop.CurrentPaths FlowShop.CallFlows Real Finset
noncomputable section
variable {p : ℝ}

theorem geo_total (hp : 0 < p) (hu : p ≤ 1) : HasSum (geomAtom p) 1 := by
  have h := geometric_law (show 0 ≤ 1-p by linarith) (by linarith)
  simpa [geomAtom,show (1:ℝ)-(1-p)=p by ring] using h

theorem geo_mean (hp : 0 < p) (hu : p ≤ 1) :
    HasSum (fun n : ℕ => geomAtom p n * (n+1:ℝ)) (1/p) := by
  have v : ‖1-p‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one v).mul_left p).add (geo_total hp hu)
  rw [show p*((1-p)/(1-(1-p))^2)+1 = 1/p by
    rw [show 1-(1-p) = p by ring]; field_simp; ring] at h
  refine h.congr_fun ?_
  intro i; unfold geomAtom; ring

theorem geo_tail (hp : 0 < p) (hu : p ≤ 1) (n : ℕ) :
    HasSum (fun i => if n ≤ i then geomAtom p i else 0) ((1-p)^n) := by
  induction n with
  | zero => simpa using geo_total hp hu
  | succ n ih =>
    have sub := ih.sub (hasSum_ite_eq n (geomAtom p n))
    rw [show (1-p)^n-geomAtom p n=(1-p)^(n+1) by unfold geomAtom; rw [pow_succ]; ring] at sub
    refine sub.congr_fun ?_
    intro i
    rcases lt_trichotomy i n with a|rfl|a
    · simp [ne_of_lt a,ne_of_gt a,not_le.mpr a, show ¬ n+1 ≤ i by omega]
    · simp
    · simp [ne_of_gt a,ne_of_lt a,a.le,show n+1 ≤ i by omega]

theorem root_success (hp : 0 < p) (hu : p ≤ 1) {n : ℕ} (h : 2 ≤ n*p)
    (f : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i) (ub : ∀ i, f i ≤ 1)
    (generated : ℝ) (good : 3/4 ≤ generated)
    (dom : ∀ i, i+1 ≤ n → generated ≤ f i) :
    1/2 ≤ ∑' i, geomAtom p i*f i := by
  have np (i) : 0 ≤ geomAtom p i := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hu) _)
  have su : Summable (fun i => geomAtom p i*f i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (np i) (nn i))
      (fun i => mul_le_of_le_one_right (np i) (ub i)) (geo_total hp hu).summable
  exact success_from_labels _ _ (fun i => n ≤ i) np (geo_total hp hu) good su.hasSum
    (geo_tail hp hu n) (fun i h' => dom i (by omega)) nn (root_tail hp hu h).le

theorem finite_read_mass (hp : 0 < p) (hu : p ≤ 1)
    (f lost reads : ℕ → ℝ) (nn : ∀ i, 0 ≤ f i) (ub : ∀ i, f i ≤ 1)
    (nl : ∀ i, 0 ≤ lost i) (ul : ∀ i, lost i ≤ i+1)
    (nr : ∀ i, 0 ≤ reads i) (ur : ∀ i, reads i ≤ i+1)
    (retain : ∀ i : ℕ, (i+1:ℝ)*f i ≤ reads i+lost i)
    (good : 1/2 ≤ ∑' i, geomAtom p i*f i)
    (small : (∑' i, geomAtom p i*lost i) ≤ (1/p)/80) :
    let ζ := p * ∑' i, geomAtom p i*reads i
    1/50 ≤ ζ ∧ ζ ≤ 1 := by
  intro ζ
  have np (i) : 0 ≤ geomAtom p i := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hu) _)
  have su : Summable (fun i => geomAtom p i*f i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (np i) (nn i))
      (fun i => mul_le_of_le_one_right (np i) (ub i)) (geo_total hp hu).summable
  have big := geo_mean hp hu
  have sr : Summable (fun i => geomAtom p i*reads i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (np i) (nr i))
      (fun i => mul_le_mul_of_nonneg_left (ur i) (np i)) big.summable
  have sl : Summable (fun i => geomAtom p i*lost i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (np i) (nl i))
      (fun i => mul_le_mul_of_nonneg_left (ul i) (np i)) big.summable
  let S := 1/p
  have sp : 0 < S := by unfold S; positivity
  let n := ⌊S/4⌋₊
  have low : (n:ℝ) ≤ S/4 := Nat.floor_le (by positivity)
  have high : S/4 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h := small_count hp hu (show p*S = 1 by unfold S; field_simp) low
  have short : HasSum (fun i => if i < n then geomAtom p i else 0)
      (∑ i ∈ range n, geomAtom p i) := by
    have hs := hasSum_sum_of_ne_finset_zero
      (s:=range n) (f:=fun i => if i < n then geomAtom p i else 0)
      (fun i hi => by simp [show ¬ i < n from fun h => hi (mem_range.mpr h)])
    rw [sum_congr (s₂:=range n) (g:=geomAtom p) rfl (fun i hi => if_pos (mem_range.mp hi))] at hs
    exact hs
  have key : (S/4) * ((∑' i, geomAtom p i*f i) - (∑ i ∈ range n, geomAtom p i)) ≤
      (∑' i, geomAtom p i*reads i) + ∑' i, geomAtom p i*lost i := by
    refine hasSum_le ?_ ((su.hasSum.sub short).mul_left (S/4)) (sr.hasSum.add sl.hasSum)
    intro i
    by_cases hi : i < n
    · rw [if_pos hi]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (mul_le_of_le_one_right (np i) (ub i)))).trans
        (add_nonneg (mul_nonneg (np i) (nr i)) (mul_nonneg (np i) (nl i)))
    · rw [if_neg hi,sub_zero,←mul_add,mul_left_comm]
      have hi' : (n:ℝ) ≤ i := by exact_mod_cast le_of_not_gt hi
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (show S/4 ≤ i+1 by linarith) (nn i)).trans (retain i)) (np i)
  have c : p*S = 1 := by unfold S; field_simp
  constructor
  · have lowMass : S/50 ≤ ∑' i, geomAtom p i*reads i := by
      change (∑' i, geomAtom p i*lost i) ≤ S/80 at small
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub good h) sp.le]
    unfold ζ
    exact le_trans (by rw [←mul_div_assoc,c]) (mul_le_mul_of_nonneg_left lowMass hp.le)
  · exact (mul_le_mul_of_nonneg_left (hasSum_le
      (fun i => mul_le_mul_of_nonneg_left (ur i) (np i)) sr.hasSum big) hp.le).trans_eq c

#print axioms root_success
#print axioms finite_read_mass
end
end FinalT2.Path

