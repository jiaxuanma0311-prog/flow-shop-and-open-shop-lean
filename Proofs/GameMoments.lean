import GameLinear

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {K J A S : Type} [Field K] [Fintype K] [Fintype J] [DecidableEq J] [Fintype A]
def err (r : J → K) (b : K) (u : Seed K J) :=
  cardR K * ind (lin r u = b) - 1

theorem covariance (r t : J → K) (b c : K) :
    avg (fun u => err r b u * err t c u) ≤ cardR K * ind (r=t) := by
  have q := card_pos K
  have h (u : Seed K J) : err r b u * err t c u =
      cardR K ^ 2 * (ind (lin r u = b)*ind (lin t u = c)) -
      cardR K * ind (lin r u = b) - cardR K * ind (lin t u = c) + 1 := by
    unfold err
    ring
  simp_rw [h]
  rw [avg_add,avg_sub,avg_sub,avg_mul,avg_mul,avg_mul,avg_const,first,first]
  by_cases e : r = t
  · have h₁ : avg (fun u : Seed K J => ind (lin r u = b)*ind (lin t u = c)) ≤ 1/cardR K := by
      rw [←first r b]
      exact avg_mono (fun u => mul_le_of_le_one_right (ind_nn _) (ind_le _))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (cardR K))
    rw [show ind (r=t) = 1 by simp [ind,e]]
    have a : cardR K ^2 * (1/cardR K) = cardR K := by field_simp; ring
    have z : cardR K * (1/cardR K) = 1 := by field_simp
    linarith
  · rw [pair r t b c e,show ind (r=t) = 0 by simp [ind,e]]
    field_simp


def fluctuation (w : A → ℝ) (r : A → J → K) (b : A → K) (u : Seed K J) : ℝ :=
  ∑ a, w a * err (r a) (b a) u

theorem variance (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a ≤ 1)
    (r : A → J → K) (b : A → K) (label : A → S)
    (consistent : ∀ a a', r a = r a' → label a = label a')
    (M : ℝ) (hM : 0 ≤ M) (cap : ∀ s, ∑ a, w a * ind (s = label a) ≤ M) :
    avg (fun u => fluctuation w r b u ^ 2) ≤ cardR K * M := by
  have q := card_pos K
  have expansion (u : Seed K J) : fluctuation w r b u ^2 =
      ∑ a, w a * ∑ d, w d * (err (r a) (b a) u * err (r d) (b d) u) := by
    rw [fluctuation,pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [expansion,avg_sum,avg_mul]
  refine le_trans ?_ (mul_le_of_le_one_left (mul_nonneg q.le hM) hm)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap (label a)) q.le)
  rw [Finset.mul_sum]
  simp_rw [avg_sum,avg_mul]
  apply Finset.sum_le_sum
  intro d _
  rw [mul_left_comm (cardR K)]
  exact mul_le_mul_of_nonneg_left
    (le_trans (covariance _ _ _ _) (mul_le_mul_of_nonneg_left
      (ind_mono (consistent a d)) q.le)) (hw d)

theorem sum_avg_cost (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a ≤ 1)
    (f : A → Seed K J → ℝ) (hf : ∀ a, avg (f a) ≤ 1 / cardR K ^2) :
    avg (fun u => ∑ a, w a * (cardR K * f a u)) ≤ 1 / cardR K := by
  have q := card_pos K
  simp_rw [avg_sum,avg_mul]
  refine le_trans ?_ (mul_le_of_le_one_left (one_div_nonneg.mpr q.le) hm)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hw a)
  exact le_trans (mul_le_mul_of_nonneg_left (hf a) q.le)
    (le_of_eq (by field_simp; ring))

/- Potential per layer, measured in units of 1 / q. -/
theorem simultaneous {Y U L : Type} [Fintype Y] [Fintype U] [Nonempty U] [Fintype L]
    (q : ℝ) (hq : 0 < q) (hl : cardR L = q)
    (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (sum_p : ∑ y, p y = 1)
    (accept high delta : L → Y → U → ℝ) (M : L → Y → ℝ)
    (major : ∀ l y u, q * accept l y u ≤ high l y u + 1 + delta l y u)
    (nn : ∀ l y u, 0 ≤ high l y u)
    (hh : ∀ l y, avg (high l y) ≤ 1/q)
    (hv : ∀ l y, avg (fun u => delta l y u ^2) ≤ q * M l y)
    (hm : ∀ l, ∑ y, p y * M l y ≤ 1/q^2) :
    ∃ y u, ∀ l, accept l y u ≤ 3/q := by
  let cost (l : L) (y : Y) (u : U) := 2 * high l y u + delta l y u ^ 2
  have each (l : L) : ∑ y, p y * avg (cost l y) ≤ 3 / q := by
    calc
      _ ≤ ∑ y, p y * (2 * (1/q) + q * M l y) := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hp y)
        unfold cost
        rw [avg_add,avg_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hh l y) (by norm_num)) (hv l y)
      _ = 2 * (1/q) + q * ∑ y, p y * M l y := by
        simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (p _) q,←Finset.mul_sum,
          ←Finset.sum_mul,sum_p,one_mul]
      _ ≤ 2 * (1/q) + q * (1/q^2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm l) hq.le)
      _ = _ := by field_simp; ring
  have total : ∑ y, p y * avg (fun u => ∑ l, cost l y u) ≤ 3 := by
    simp_rw [avg_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum (fun l _ => each l)) (le_of_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change cardR L * (3/q) = 3
    rw [hl]; field_simp
  by_contra! bad
  have gt (y : Y) (u : U) : 3 < ∑ l, cost l y u := by
    obtain ⟨l,h⟩ := bad y u
    have a := (div_lt_iff₀ hq).mp h
    have b : 3 < cost l y u := by
      unfold cost
      nlinarith [major l y u,sq_nonneg (delta l y u - 1)]
    exact lt_of_lt_of_le b (Finset.single_le_sum (f:=fun i => cost i y u)
      (fun i _ => add_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (nn i y u)) (sq_nonneg (delta i y u)))
      (Finset.mem_univ l))
  obtain ⟨y,hy⟩ : ∃ y, 0 < p y := by
    by_contra! h
    have b := Finset.sum_nonpos (s:=Finset.univ) (fun y _ => h y)
    linarith
  have gap (z : Y) : 3 < avg (fun u => ∑ l, cost l z u) := by
    rw [← avg_const (U:=U) 3]
    exact avg_strict (gt z)
  have h := Finset.sum_lt_sum
    (s:=Finset.univ) (fun z _ => mul_le_mul_of_nonneg_left (gap z).le (hp z))
    ⟨y,Finset.mem_univ _,mul_lt_mul_of_pos_left (gap y) hy⟩
  rw [←Finset.sum_mul,sum_p,one_mul] at h
  exact (not_lt.mpr total) h

end
end FlowShop.Game
