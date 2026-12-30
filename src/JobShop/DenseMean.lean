import JobShop.DenseCount

noncomputable section
namespace JS.Dense
open Finset
open scoped Classical
variable {J : Type} [Fintype J] [Nonempty J] {d n : ℕ} {a : ℝ}

lemma sum_joint (Y : J → Finset J) (d : ℕ) (x : Fin n → J) (ha : 0 < a) :
    (∑ u ∈ large Y a, avg (joint (d:=d) Y u x)) ≤
      1 / (d+1:ℝ) * (Fintype.card J * (1 / (a * Fintype.card J))^n) := by
  let g : ℝ := Fintype.card J
  let W := common Y x
  let z := (W.card : ℝ) / g
  let c := (1 / (a * g))^n
  have hg : 0 < g := by unfold g; positivity
  have hz0 : 0 ≤ z := by unfold z; positivity
  have hz1 : z ≤ 1 := (div_le_iff₀ hg).mpr (by
    rw [one_mul]; unfold g; exact_mod_cast card_le_univ W)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : 0 ≤ (1-z)^d * c := mul_nonneg (pow_nonneg (sub_nonneg.mpr hz1) _) hc
  calc
    _ ≤ ∑ u ∈ large Y a, mark (u ∈ W) * ((1-z)^d*c) :=
      sum_le_sum (fun _ hu => joint_avg Y d x ha hu)
    _ ≤ (W.card : ℝ) * ((1-z)^d*c) := by
      rw [← sum_mul, mark_sum _ (fun u => u ∈ W)]
      apply mul_le_mul_of_nonneg_right _ hc'
      exact_mod_cast card_le_card (show (large Y a).filter (fun u => u ∈ W) ⊆ W from
        fun _ hu => (mem_filter.mp hu).2)
    _ = z * (1-z)^d * (g * c) := by
      dsimp only [z]
      field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (z_bound hz0 hz1 d) (mul_nonneg hg.le hc)

lemma all_joint (Y : J → Finset J) (d n : ℕ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hn : n ≤ 5) (hU : a * Fintype.card J ≤ ((large Y a).card : ℝ)) :
    (∑ u ∈ large Y a, ∑ x : Fin n → J, avg (joint (d:=d) Y u x)) ≤
      ((large Y a).card : ℝ) * ((1/a)^6 / (d+1:ℝ)) := by
  let g : ℝ := Fintype.card J
  have hg : 0 < g := by unfold g; positivity
  have hp : (1 / a)^(n+1) ≤ (1/a)^6 := by
    apply pow_le_pow_right₀
    · exact (le_div_iff₀ ha).mpr (by simpa)
    · omega
  calc
    _ = ∑ x : Fin n → J, ∑ u ∈ large Y a, avg (joint (d:=d) Y u x) := sum_comm
    _ ≤ ∑ _x : Fin n → J, 1 / (d+1:ℝ) * (g * (1/(a*g))^n) :=
      sum_le_sum fun x _ => sum_joint Y d x ha
    _ = a * g * ((1/a)^(n+1) / (d+1:ℝ)) := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      change g^n * _ = _
      rw [pow_succ, div_pow, div_pow, mul_pow]
      field_simp; ring
    _ ≤ _ := mul_le_mul hU (div_le_div_of_nonneg_right hp (by positivity))
      (by positivity) (by positivity)

def failure (a : ℝ) (d : ℕ) : ℝ := 5*(1-a)^d + (1/a)^6 / (d+1:ℝ)

lemma row_failure (Y : J → Finset J) (d n : ℕ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hn : n ≤ 5) (hU : a * Fintype.card J ≤ ((large Y a).card : ℝ)) :
    (∑ u ∈ large Y a, avg (fun w : Row J d n => mark (¬ Success Y u w))) ≤
      ((large Y a).card : ℝ) * failure a d := by
  have hf (u : J) (hu : u ∈ large Y a) :
      avg (fun w : Row J d n => ∑ i, mark (Miss (Y u) (w.2 i))) ≤ 5*(1-a)^d := by
    rw [avg_sum]
    have hit : (1 - ((Y u).card : ℝ) / Fintype.card J)^d ≤ (1-a)^d := by
      apply pow_le_pow_left₀
      · apply sub_nonneg.mpr
        apply (div_le_iff₀ (by positivity : 0 < (Fintype.card J : ℝ))).mpr
        rw [one_mul]
        exact_mod_cast card_le_univ (Y u)
      · exact sub_le_sub_left ((le_div_iff₀ (by positivity)).mpr (mem_filter.mp hu).2) 1
    calc
      _ ≤ ∑ _i : Fin n, (1-a)^d := by
        apply sum_le_sum
        intro i _
        rw [avg_one_coord (B:=Word J d) (fun w : Word J d => mark (Miss (Y u) w)) i, miss_avg]
        exact hit
      _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (pow_nonneg (by linarith) _)
  calc
    _ ≤ ∑ u ∈ large Y a, (5*(1-a)^d + ∑ x : Fin n → J, avg (joint (d:=d) Y u x)) := by
      apply sum_le_sum
      intro u hu
      apply (avg_mono (fun w : Row J d n => fail_le Y u w)).trans
      rw [avg_add, avg_sum univ (fun w : Row J d n => fun x => joint Y u x w)]
      exact add_le_add_right (hf u hu) _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, failure, mul_add]
      exact add_le_add_left (all_joint Y d n ha ha1 hn hU) _

/-- The choice of list length is made after the density constant has been set. -/
theorem choose_length {C γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hγ : 0 < γ) :
    ∃ d : ℕ, 0 < d ∧ 5 * C^6 * failure a d < γ := by
  open Filter in
  have h : Tendsto (fun d : ℕ => failure a d) atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-a by linarith)
      (show 1-a < 1 by linarith)
    have hd : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa only [failure, div_eq_mul_inv, mul_zero, add_zero] using (hp.const_mul 5).add (hd.inv_tendsto_atTop.const_mul ((1/a)^6))
  open Filter in
  have ht : Tendsto (fun d : ℕ => 5 * C^6 * failure a d) atTop (nhds 0) := by
    simpa using h.const_mul (5 * C^6)
  open Filter in
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hγ))).exists
end JS.Dense
