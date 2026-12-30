import Mathlib.Tactic

/-! Finite counting for the agreeing-pairs lemma. -/
noncomputable section
namespace JS.Dense
open Finset
open scoped Classical

def mark (P : Prop) : ℝ := if P then 1 else 0
@[simp] lemma mark_true {P : Prop} (h : P) : mark P = 1 := if_pos h
@[simp] lemma mark_false {P : Prop} (h : ¬P) : mark P = 0 := if_neg h
lemma mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num
lemma mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num

variable {I A B J : Type} {d n : ℕ}

lemma mark_sum (s : Finset I) (P : I → Prop) [DecidablePred P] :
    ∑ i ∈ s, mark (P i) = ((s.filter P).card : ℝ) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h]

lemma all_mark [Fintype I] (P : I → Prop) :
    mark (∀ i, P i) = ∏ i, mark (P i) := by
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [mark_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (mark_false hi)).symm

def avg [Fintype A] (f : A → ℝ) : ℝ := (∑ a, f a) / Fintype.card A

section
variable [Fintype A]
lemma avg_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)
lemma avg_nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun a _ => h a) (by positivity)
lemma avg_add (f g : A → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]
lemma avg_mul (c : ℝ) (f : A → ℝ) : avg (fun a => c * f a) = c * avg f := by
  simp [avg, ← mul_sum, mul_div_assoc]
lemma avg_mul' (c : ℝ) (f : A → ℝ) : avg (fun a => f a * c) = avg f * c := by
  simp [avg, ← sum_mul, div_mul_eq_mul_div]
lemma avg_sum (s : Finset I) (f : A → I → ℝ) :
    avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg (fun a => f a i) := by
  unfold avg
  rw [sum_comm, sum_div]
lemma avg_const [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  simp [avg, mul_div_cancel_left₀, Fintype.card_ne_zero]
lemma avg_bound [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : avg f ≤ c :=
  (avg_mono (g := fun _ => c) h).trans_eq (avg_const c)
lemma avg_coord (f : Fin n → A → ℝ) :
    avg (fun w : Fin n → A => ∏ i, f i (w i)) =
    ∏ i, avg (f i) := by
  unfold avg
  rw [prod_div_distrib, Fintype.prod_sum (κ := fun _ => A) f, Fintype.card_fun]
  simp
lemma avg_pair [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    avg (fun w : A × B => f w.1 * g w.2) = avg f * avg g := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  simp [← mul_sum, ← sum_mul]
lemma avg_one_coord [Nonempty A] [Fintype B] [Nonempty B] (f : A → ℝ) (i : Fin n) :
    avg (fun w : B × (Fin n → A) => f (w.2 i)) = avg f := by
  let g := fun (j : Fin n) (a : A) => if j = i then f a else 1
  calc
    _ = avg (fun w : B × (Fin n → A) => (1:ℝ) * ∏ j, g j (w.2 j)) := by simp [g]
    _ = avg (fun _ : B => 1) * ∏ j, avg (g j) := by
      rw [avg_pair (fun _ : B => 1) (fun w : Fin n → A => ∏ j, g j (w j)), avg_coord]
    _ = avg f := by
      rw [avg_const, one_mul, prod_eq_single i]
      · simp [g]
      · intro j _ h
        simp [g, h, avg_const]
      · simp
end

abbrev Word (J : Type) (d : ℕ) := Fin d → J
abbrev Row (J : Type) (d n : ℕ) := Word J d × (Fin n → Word J d)

def Miss (Y : Finset J) (w : Word J d) : Prop := ∀ i, w i ∉ Y
def First (Y : Finset J) (w : Word J d) (x : J) : Prop :=
  ∃ i, w i = x ∧ x ∈ Y ∧ ∀ j, j < i → w j ∉ Y

theorem first_unique {Y : Finset J} {w : Word J d} {x y : J}
    (hx : First Y w x) (hy : First Y w y) : x = y := by
  obtain ⟨i, rfl, hxi, hi⟩ := hx
  obtain ⟨j, rfl, hyj, hj⟩ := hy
  rcases lt_trichotomy i j with h|h|h
  · exact (hj i h hxi).elim
  · rw [h]
  · exact (hi j h hyj).elim

lemma first_exists {Y : Finset J} {w : Word J d} (h : ¬Miss Y w) : ∃ x, First Y w x := by
  let s := univ.filter (fun i => w i ∈ Y)
  have ne : s.Nonempty := by
    unfold Miss at h
    push_neg at h
    simpa [s, Finset.Nonempty] using h
  let i := s.min' ne
  refine ⟨w i, i, rfl, (mem_filter.mp (s.min'_mem ne)).2, ?_⟩
  intro j hj hjY
  exact (not_le.mpr hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _, hjY⟩))

section
variable [Fintype J] [Nonempty J]

theorem miss_avg (d : ℕ) (Y : Finset J) :
    avg (fun w : Word J d => mark (Miss Y w)) =
      (1 - (Y.card : ℝ) / Fintype.card J)^d := by
  have hf : avg (fun x : J => mark (x ∉ Y)) = 1 - (Y.card : ℝ) / Fintype.card J := by
    have ht : ∀ x : J, mark (x ∉ Y) = 1 - mark (x ∈ Y) := by
      intro x; by_cases h : x ∈ Y <;> simp [h]
    unfold avg
    simp_rw [ht, sum_sub_distrib, mark_sum univ (fun x => x ∈ Y)]
    have hg : (Fintype.card J : ℝ) ≠ 0 := by positivity
    simp [sub_div, hg]
  simp_rw [Miss, all_mark, avg_coord (fun _ : Fin d => fun x : J => mark (x ∉ Y)), hf]
  simp

omit [Nonempty J] in
lemma swap_first (d : ℕ) (Y : Finset J) {x y : J} (hx : x ∈ Y) (hy : y ∈ Y) :
    avg (fun w : Word J d => mark (First Y w x)) =
      avg (fun w : Word J d => mark (First Y w y)) := by
  let s := Equiv.swap x y
  have hs (z : J) : s z ∈ Y ↔ z ∈ Y := by
    simp only [s, Equiv.swap_apply_def]
    split_ifs with h k
    · simp [h, hx, hy]
    · simp [k, hx, hy]
    · rfl
  have he (z : J) : s z = y ↔ z = x := by
    have e : s z = s x ↔ z = x := s.injective.eq_iff
    simpa only [s, Equiv.swap_apply_left] using e
  unfold avg
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin d)) s) _ _ ?_
  intro w
  change mark (First Y w x) = mark (First Y (fun j => s (w j)) y)
  simp only [First, hs, he, hx, hy]

lemma first_avg_le (d : ℕ) (Y : Finset J) (x : J) (hY : 0 < (Y.card : ℝ)) :
    avg (fun w : Word J d => mark (First Y w x)) ≤ 1 / Y.card := by
  by_cases hx : x ∈ Y
  · apply (le_div_iff₀ hY).mpr
    calc
      _ = ∑ y ∈ Y, avg (fun w : Word J d => mark (First Y w x)) := by simp [mul_comm]
      _ = ∑ y ∈ Y, avg (fun w : Word J d => mark (First Y w y)) :=
        sum_congr rfl (fun y hy => swap_first d Y hx hy)
      _ = avg (fun w : Word J d => ∑ y ∈ Y, mark (First Y w y)) :=
        (avg_sum Y (fun w : Word J d => fun y => mark (First Y w y))).symm
      _ ≤ 1 := by
        apply avg_bound
        intro w
        rw [mark_sum Y (First Y w)]
        have hcard : (Y.filter (First Y w)).card ≤ 1 := by
          apply card_le_one.mpr
          intro u hu v hv
          exact first_unique (mem_filter.mp hu).2 (mem_filter.mp hv).2
        exact_mod_cast hcard
  · have h (w : Word J d) : ¬ First Y w x := by
      rintro ⟨i, _, hxi, _⟩; exact hx hxi
    simp only [mark_false (h _), avg_const]
    positivity
end
end JS.Dense
