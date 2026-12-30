import SeedExistTable

/-! Deterministic construction of one common table.
The partial-table objective is the conditional expectation of a rational
exponential-moment majorant, so that comparing it never evaluates exp. -/
namespace FinalT2.Path
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence Finset Real

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty A]

def least (f : A → ℚ) : A → List A → A
  | z, [] => z
  | z, x :: xs => least f (if f x ≤ f z then x else z) xs

omit [Fintype A] [Nonempty A] in
theorem least_le (f : A → ℚ) (z : A) (l : List A) :
    f (least f z l) ≤ f z ∧ ∀ x ∈ l, f (least f z l) ≤ f x := by
  induction l generalizing z with
  | nil => simp [least]
  | cons x l ih =>
    rw [least]
    let b := if f x ≤ f z then x else z
    have b₁ : f b ≤ f z := by unfold b; split <;> simp [*]
    have b₂ : f b ≤ f x := by unfold b; split <;> linarith
    exact ⟨(ih b).1.trans b₁, fun y hy => by
      rcases List.mem_cons.mp hy with rfl|h
      · exact (ih b).1.trans b₂
      · exact (ih b).2 _ h⟩

def numerator (d : ℕ) (f : I → A → Bool) (i : I) (x : A) : ℚ :=
  2 * d + (f i x).toNat

def weight (d : ℕ) (f : I → A → Bool) (i : I) (x : A) : ℚ :=
  numerator d f i x * Fintype.card A / ∑ z, numerator d f i z

def potential (d : ℕ) (f : I → A → Bool) {n : ℕ} (r : Fin n → A) : ℚ :=
  ∑ i, ∏ k, weight d f i (r k)

def fill (d : ℕ) (f : I → A → Bool) (z : A) (l : List A) : (n : ℕ) → Fin n → A
  | 0 => Fin.elim0
  | n+1 =>
    let r := fill d f z l n
    let u := fun x => potential d f (Fin.cons (α:=fun _ : Fin (n+1) => A) x r)
    Fin.cons (least u z l) r

omit [Fintype I] in
theorem den_pos {d : ℕ} (hd : 0 < d) (f : I → A → Bool) (i : I) :
    0 < ∑ z, numerator d f i z := by
  exact sum_pos (fun _ _ => by unfold numerator; positivity) univ_nonempty

omit [Fintype I] in
theorem weight_sum {d : ℕ} (hd : 0 < d) (f : I → A → Bool) (i : I) :
    ∑ x, weight d f i x = Fintype.card A := by
  simp only [weight, div_eq_mul_inv, ←sum_mul]
  have h := (den_pos hd f i).ne'
  field_simp

theorem one_step {d n : ℕ} (hd : 0 < d) (f : I → A → Bool) (z : A) (l : List A)
    (full : ∀ x, x ∈ l) (r : Fin n → A) :
    let u := fun x => potential d f (Fin.cons (α:=fun _ : Fin (n+1) => A) x r)
    u (least u z l) ≤ potential d f r := by
  intro u
  have av : ∑ x, u x = ∑ _x : A, potential d f r := by
    simp only [u, potential,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [sum_comm, sum_const,card_univ,nsmul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←sum_mul, weight_sum hd]
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty av.le
  exact ((least_le u z l).2 x (full x)).trans hx

theorem fill_le {d : ℕ} (hd : 0 < d) (f : I → A → Bool) (z : A) (l : List A)
    (full : ∀ x, x ∈ l) (n : ℕ) :
    potential d f (fill d f z l n) ≤ Fintype.card I := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    rw [fill]
    exact (one_step hd f z l full _).trans ih

noncomputable def value (f : I → A → Bool) (i : I) (x : A) : ℝ :=
  ((f i x).toNat : ℝ)

omit [Fintype I] in
theorem weight_eq {d : ℕ} (hd : 0 < d) (f : I → A → Bool) (i : I) (x : A) :
    let t := 1/(d:ℝ)/2
    (weight d f i x:ℝ) = (1+t*value f i x) / (1+t*mean (value f i)) := by
  intro t
  have ap : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have dp : (0:ℝ) < d := by positivity
  simp only [weight, numerator, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  unfold t mean value
  have nn : 0 ≤ ∑ z, ((f i z).toNat:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  field_simp; ring

omit [Fintype I] in
theorem weight_lower {d : ℕ} (hd : 0 < d) (f : I → A → Bool) (i : I) (x : A) :
    let t := 1/(d:ℝ)/2
    exp (t*(value f i x - mean (value f i)) - t^2) ≤ (weight d f i x:ℝ) := by
  intro t
  have v₁ : 0 ≤ value f i x := Nat.cast_nonneg _
  have v₂ : value f i x ≤ 1 := by unfold value; cases (f i x) <;> norm_num
  have nn : 0 ≤ mean (value f i) :=
    div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have tp : 0 < t := by unfold t; positivity
  rw [weight_eq hd]
  rw [show t*(value f i x - mean (value f i)) - t^2 =
    t*value f i x - t^2 - t*mean (value f i) by ring, exp_sub]
  exact div_le_div₀ (by positivity) (tangent v₁ v₂ tp.le) (by positivity)
    (by rw [add_comm]; exact add_one_le_exp _)

theorem table_bound {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (f : I → A → Bool)
    (z : A) (l : List A) (full : ∀ x, x ∈ l)
    (count : (Fintype.card I : ℝ) ≤ exp (n * (1/(d:ℝ))^2 / 4)) (i : I) :
    mean (fun k => value f i (fill d f z l n k)) ≤ mean (value f i) + 1/(d:ℝ) := by
  let r := fill d f z l n
  let t := 1/(d:ℝ)/2
  have pos (j : I) (k : Fin n) : 0 ≤ weight d f j (r k) := by
    unfold weight numerator
    positivity
  have one : ∏ k, weight d f i (r k) ≤ (Fintype.card I : ℚ) :=
    (single_le_sum (f:=fun j => ∏ k, weight d f j (r k))
      (fun j _ => prod_nonneg fun k _ => pos j k) (mem_univ i)).trans (fill_le hd f z l full n)
  have cast : (∏ k, (weight d f i (r k):ℝ)) ≤ Fintype.card I := by
    rw [← Rat.cast_prod]; exact_mod_cast one
  have h : exp (∑ k, (t*(value f i (r k) - mean (value f i))-t^2)) ≤
      exp (n * (1/(d:ℝ))^2 / 4) := by
    rw [exp_sum]
    exact (prod_le_prod (fun _ _ => (exp_pos _).le)
      (fun k _ => weight_lower hd f i (r k))).trans (cast.trans count)
  rw [exp_le_exp] at h
  simp only [t,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at h
  rw [mean,Fintype.card_fin,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1/(d:ℝ))
  change 1/(d:ℝ) * (∑ k, value f i (r k)) ≤ _
  linarith
end FinalT2.Path

