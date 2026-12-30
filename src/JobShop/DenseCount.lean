import JobShop.DenseBasics

/-! A joint bound before conditioning on the success of the bit lists. -/
noncomputable section
namespace JS.Dense
open Finset
open scoped Classical
variable {J : Type} [Fintype J] {d n : ℕ}

def common (Y : J → Finset J) (x : Fin n → J) : Finset J :=
  univ.filter (fun u => ∀ i, x i ∈ Y u)

@[simp] lemma mem_common {Y : J → Finset J} {x : Fin n → J} {u : J} :
    u ∈ common Y x ↔ ∀ i, x i ∈ Y u := by simp [common]

def large (Y : J → Finset J) (a : ℝ) : Finset J :=
  univ.filter (fun u => a * Fintype.card J ≤ ((Y u).card : ℝ))

theorem many_large [Nonempty J] (Y : J → Finset J) {a : ℝ} (ha : 0 < a)
    (h : 2 * a * (Fintype.card J : ℝ)^2 ≤ ∑ u, ((Y u).card : ℝ)) :
    a * Fintype.card J ≤ ((large Y a).card : ℝ) := by
  let g : ℝ := Fintype.card J
  have hg : 0 < g := by unfold g; positivity
  have h1 : (∑ u, ((Y u).card : ℝ)) ≤
      ∑ u, (mark (u ∈ large Y a) * g + a * g) := by
    apply sum_le_sum
    intro u _
    by_cases hu : u ∈ large Y a
    · rw [mark_true hu, one_mul]
      exact le_add_of_le_of_nonneg
        (by unfold g; exact_mod_cast card_le_univ (Y u)) (by positivity)
    · rw [mark_false hu, zero_mul, zero_add]
      exact (lt_of_not_ge (fun hr => hu (mem_filter.mpr ⟨mem_univ _, hr⟩))).le
  rw [sum_add_distrib, ← sum_mul, mark_sum univ (fun u => u ∈ large Y a)] at h1
  simp only [filter_mem_eq_inter, univ_inter, sum_const, card_univ, nsmul_eq_mul] at h1
  apply le_of_mul_le_mul_right _ hg
  unfold g at *
  linarith

theorem z_bound {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (d : ℕ) :
    z * (1-z)^d ≤ 1 / (d+1:ℝ) := by
  have hsum : (d+1:ℝ) * (1-z)^d ≤ ∑ i ∈ range (d+1), (1-z)^i := by
    calc
      _ = ∑ _i ∈ range (d+1), (1-z)^d := by simp
      _ ≤ _ := sum_le_sum fun i hi =>
        pow_le_pow_of_le_one (sub_nonneg.mpr h1) (by linarith) (Nat.le_of_lt_succ (mem_range.mp hi))
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d+1)).mpr
  have he := mul_geom_sum (1-z) (d+1)
  have hpow : 0 ≤ (1-z)^(d+1) := pow_nonneg (by linarith) _
  linarith [mul_le_mul_of_nonneg_left hsum h0]

def Success (Y : J → Finset J) (u : J) (w : Row J d n) : Prop :=
  ∃ x : Fin n → J, (∀ i, First (Y u) (w.2 i) (x i)) ∧ ∃ t, w.1 t ∈ common Y x

def joint (Y : J → Finset J) (u : J) (x : Fin n → J) (w : Row J d n) : ℝ :=
  mark (Miss (common Y x) w.1) * ∏ i, mark (First (Y u) (w.2 i) (x i))

lemma joint_nonneg (Y : J → Finset J) (u : J) (x : Fin n → J) (w : Row J d n) :
    0 ≤ joint Y u x w :=
  mul_nonneg (mark_nonneg _) (prod_nonneg fun _ _ => mark_nonneg _)

lemma fail_le (Y : J → Finset J) (u : J) (w : Row J d n) :
    mark (¬ Success Y u w) ≤
    (∑ i, mark (Miss (Y u) (w.2 i))) + ∑ x, joint Y u x w := by
  have hp : 0 ≤ ∑ i, mark (Miss (Y u) (w.2 i)) := sum_nonneg fun _ _ => mark_nonneg _
  have hq : 0 ≤ ∑ x, joint Y u x w := sum_nonneg fun _ _ => joint_nonneg _ _ _ _
  by_cases h : Success Y u w
  · rw [mark_false (not_not.mpr h)]
    exact add_nonneg hp hq
  rw [mark_true h]
  by_cases hm : ∃ i, Miss (Y u) (w.2 i)
  · obtain ⟨i, hi⟩ := hm
    apply le_add_of_le_of_nonneg _ hq
    exact (mark_true hi).symm.le.trans (single_le_sum
      (f := fun j => mark (Miss (Y u) (w.2 j))) (fun _ _ => mark_nonneg _) (mem_univ i))
  push_neg at hm
  choose x hx using fun i => first_exists (hm i)
  have ht : Miss (common Y x) w.1 := fun i hi => h ⟨x, hx, i, hi⟩
  apply le_add_of_nonneg_of_le hp
  have h1 : joint Y u x w = 1 := by simp [joint, ht, hx]
  exact h1.symm.le.trans (single_le_sum
    (f := fun y => joint Y u y w) (fun _ _ => joint_nonneg _ _ _ _) (mem_univ x))

variable [Nonempty J]
lemma joint_avg (Y : J → Finset J) (d : ℕ) (x : Fin n → J) {a : ℝ} (ha : 0 < a)
    {u : J} (hu : u ∈ large Y a) :
    avg (joint (d:=d) Y u x) ≤
      mark (u ∈ common Y x) *
      ((1 - ((common Y x).card : ℝ) / Fintype.card J)^d *
       (1 / (a * Fintype.card J))^n) := by
  have hdeg := (mem_filter.mp hu).2
  have hy : 0 < ((Y u).card : ℝ) := lt_of_lt_of_le (by positivity) hdeg
  let f (i : Fin n) (w : Word J d) := mark (First (Y u) w (x i))
  have he : avg (joint (d:=d) Y u x) =
      (1 - ((common Y x).card : ℝ) / Fintype.card J)^d * ∏ i, avg (f i) := by
    unfold joint
    rw [avg_pair (fun w : Word J d => mark (Miss (common Y x) w))
      (fun v : Fin n → Word J d => ∏ i, f i (v i)), avg_coord f, miss_avg]
  rw [he]
  by_cases hc : u ∈ common Y x
  · rw [mark_true hc, one_mul]
    have hpos : 0 ≤ (1 - ((common Y x).card : ℝ) / Fintype.card J)^d := by
      rw [← miss_avg]
      exact avg_nonneg (fun w => mark_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hpos
    have hcmp (i : Fin n) : avg (f i) ≤ 1 / (a * Fintype.card J) :=
      (first_avg_le d (Y u) (x i) hy).trans
        (one_div_le_one_div_of_le (by positivity) hdeg)
    simpa using prod_le_prod (s:=univ) (f:=fun i => avg (f i))
      (g:=fun _ => 1 / (a * Fintype.card J))
      (fun i _ => avg_nonneg (fun w => mark_nonneg (First (Y u) w (x i)))) (fun i _ => hcmp i)
  · rw [mark_false hc, zero_mul]
    simp only [mem_common, not_forall] at hc
    obtain ⟨i, hi⟩ := hc
    have hf : avg (f i) = 0 := by
      have h0 (w : Word J d) : ¬First (Y u) w (x i) := by
        rintro ⟨_, _, hxi, _⟩; exact hi hxi
      simp [f, h0, avg_const]
    rw [prod_eq_zero (mem_univ i) hf, mul_zero]
end JS.Dense
