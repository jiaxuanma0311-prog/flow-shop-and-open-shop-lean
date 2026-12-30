import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lemma 6. Countably many possible lengths of a child list.
All random variables below are real-valued. -/
namespace FlowShop.CallFlows

open Real Finset

theorem geometric_law {p : ℝ} (h : 0 ≤ p) (h' : p < 1) :
    HasSum (fun k : ℕ => (1-p)*p^k) (1 : ℝ) := by
  have hs := (hasSum_geometric_of_lt_one h h').mul_left (1-p)
  rw [mul_inv_cancel₀ (by linarith : 1-p ≠ 0)] at hs
  exact hs

/-- f k and g k are conditional CDFs given k+1 visits, already
    averaged over the first child. No deterministic cutoff on k. -/
theorem independent_comparison {p ε u : ℝ} (h : 0 ≤ p) (h' : p < 1)
    (f g : ℕ → ℝ)
    (point : ∀ k, 0 ≤ f k ∧ f k ≤ g k ∧ g k ≤ 1)
    (bounds : u ≤ 1)
    (layer : u ≤ (∑' k : ℕ, (1-p)*p^k*f k) + ε) :
    u ≤ min 1 ((∑' k : ℕ, (1-p)*p^k*g k) + ε) := by
  have sum : ∀ z : ℕ → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ 1) →
      Summable (fun k => (1-p)*p^k*z k) := by
    intro z hz
    have poss : ∀ k : ℕ, 0 ≤ (1-p)*p^k := fun k =>
      mul_nonneg (by linarith) (pow_nonneg h k)
    exact Summable.of_nonneg_of_le (fun k => mul_nonneg (poss k) (hz k).1)
      (fun k => mul_le_of_le_one_right (poss k) (hz k).2) (geometric_law h h').summable
  have sf := sum f (fun k => ⟨(point k).1, (point k).2.1.trans (point k).2.2⟩)
  have sg := sum g (fun k => ⟨(point k).1.trans (point k).2.1, (point k).2.2⟩)
  exact le_min bounds (layer.trans (add_le_add_right (sf.tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (point k).2.1
      (mul_nonneg (by linarith) (pow_nonneg h k))) sg) _))

/-- The first-child split in real arithmetic. If the first child
    finishes and the continuation coin succeeds, the independent
    remainder has the full parent law. -/
def Split (p x x₂ y y₂ : ℝ) : Prop :=
  y = (1-p)*x + p*(x+y) ∧
  y₂ = (1-p)*x₂ + p*(x₂ + y₂ + 2*x*y)

theorem moments {r p : ℝ} (hr : (1-p)*r = 1)
    (m v : ℕ → ℝ) (base : m 0 = 1 ∧ v 0 = 1)
    (split : ∀ j, Split p (m j) (v j) (m (j+1)) (v (j+1)))
    (j : ℕ) : m j = r^j ∧ v j = 2*(r^j)^2 - r^j := by
  induction j with
  | zero => simp [base.1, base.2]; norm_num
  | succ j ih =>
    obtain ⟨a,b⟩ := split j
    have hmain : m (j+1) = m j*r := by
      have aux : (1-p) * m (j+1) = m j := by linarith
      rw [← aux, mul_right_comm, hr, one_mul]
    rw [hmain, ih.1, pow_succ]
    refine ⟨rfl, ?_⟩
    rw [hmain, ih.1, ih.2] at b
    have h' : p*r = r-1 := by linarith
    have aux : (1-p) * v (j+1) =
        2*(r^j)^2 - r^j + 2*(r^j)^2*(p*r) := by linarith
    rw [h'] at aux
    calc
      _ = (1-p)*v (j+1)*r := by rw [mul_right_comm, hr, one_mul]
      _ = _ := by rw [aux]; ring

/-- A weighted sum over any countable outcome space. Neither the reset
    event nor the timeout event must be independent of the call count. -/
theorem deletion_cost {Ω : Type} (w Z : Ω → ℝ) (E : Ω → Prop) [DecidablePred E]
    {δ s v e loss : ℝ} (hw : ∀ i, 0 ≤ w i) (hd : 0 < δ) (hs : 0 < s)
    (hsq : HasSum (fun i => w i * Z i ^ 2) v) (hv : v ≤ 2*s^2)
    (he : HasSum (fun i => w i * (if E i then 1 else 0)) e) (he' : e ≤ δ)
    (hl : HasSum (fun i => w i * (if E i then Z i else 0)) loss) :
    loss ≤ Real.sqrt (2*δ)*s := by
  let c := Real.sqrt (2*δ)*s
  have hc : 0 < c := by unfold c; positivity
  have sc : c^2 = 2*δ*s^2 := by
    unfold c
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have cmp : 2*δ*c * loss ≤ δ^2*v + c^2*e := by
    apply hasSum_le _ (hl.mul_left (2*δ*c)) ((hsq.mul_left (δ^2)).add (he.mul_left (c^2)))
    intro i
    dsimp only
    by_cases h : E i
    · simp only [if_pos h, mul_one]
      nlinarith [mul_nonneg (hw i) (sq_nonneg (δ*Z i - c))]
    · simp only [if_neg h, mul_zero, add_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hw i) (sq_nonneg _))
  have upper := add_le_add (mul_le_mul_of_nonneg_left hv (sq_nonneg δ))
    (mul_le_mul_of_nonneg_left he' (sq_nonneg c))
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ*c by positivity)
  change 2*δ*c*loss ≤ 2*δ*c*c
  exact cmp.trans (upper.trans (by rw [← mul_assoc, mul_assoc (2*δ), ← pow_two, sc]; nlinarith))

/-- Contributions of reset ancestors at depth k. The finite index α can
    combine the ancestor node and the input time. M counts expected
    invocations, not just invocations still present after deletions. -/
theorem deleted_total {α : Type} [Fintype α] {j : ℕ} {r δ lost : ℝ}
    (M cost : ℕ → α → ℝ)
    (mass : ∀ k < j, ∑ a, M k a = r^k)
    (pos : ∀ k < j, ∀ a, 0 ≤ M k a)
    (conditional : ∀ k < j, ∀ a, cost k a ≤ Real.sqrt (2*δ)*r^(j-k))
    (cover : lost ≤ ∑ k ∈ range j, ∑ a, M k a * cost k a) :
    lost ≤ j * Real.sqrt (2*δ) * r^j := by
  apply cover.trans
  calc
    _ ≤ ∑ _k ∈ range j, Real.sqrt (2*δ) * r^j := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have hk' := Finset.mem_range.mp hk
      calc
        _ ≤ ∑ a, M k a * (Real.sqrt (2*δ)*r^(j-k)) :=
          Finset.sum_le_sum (fun a _ =>
            mul_le_mul_of_nonneg_left (conditional k hk' a) (pos k hk' a))
        _ = _ := by
          rw [← Finset.sum_mul, mass k hk', mul_left_comm, ← pow_add,
            Nat.add_sub_of_le hk'.le]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- Equation (4), first part. Input k and output k are *unconditional*
    expected counts, including the probability of reaching visit k+1.
    Output is for the predecessor child, including wraparound. -/
theorem child_arrival {p B r a : ℝ} (hb : B ≠ 0) (hr : (1-p)*r = 1)
    (arrival departure : ℕ → ℝ)
    (first : arrival 0 = a/B)
    (restart : ∀ k, arrival (k+1) = p * departure k)
    (hs : Summable arrival) :
    (B/r)*(∑' k, arrival k) =
      (1-p)*a + p*((B/r)*(∑' k, departure k)) := by
  have hr' : r ≠ 0 := by intro z; rw [z, mul_zero] at hr; norm_num at hr
  rw [hs.tsum_eq_zero_add, first]
  simp only [restart, tsum_mul_left]
  rw [mul_add]
  congr 1
  · rw [(eq_div_iff hr').mpr hr]
    field_simp
    ring
  · ring

/-- Equation (4), second part. Aggregate stopping over all visits
    of all children. Uniform averages are written as division by B. -/
theorem final_child {α : Type} [Fintype α] {p B r : ℝ} (hb : B ≠ 0)
    (hr : (1-p)*r = 1) (depart stop : α → ℕ → ℝ)
    (coin : ∀ i k, stop i k = (1-p) * depart i k) :
    (∑ i, ∑' k, stop i k) = (∑ i, (B/r)*(∑' k, depart i k))/B := by
  have hr' : r ≠ 0 := by intro z; rw [z, mul_zero] at hr; norm_num at hr
  simp only [coin, tsum_mul_left]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have inv : 1-p = 1/r := (eq_div_iff hr').mpr hr
  rw [inv]
  field_simp
  ring

/-- Two departure distributions with the same unaffected part and
    at most ε mass moved by resets. -/
theorem reset_l1 {α : Type} [Fintype α] (c b keep : α → ℝ) {ε : ℝ}
    (hc : ∀ i, keep i ≤ c i) (hb : ∀ i, keep i ≤ b i)
    (mc : ∑ i, c i = 1) (mb : ∑ i, b i = 1) (mk : 1-ε ≤ ∑ i, keep i) :
    ∑ i, |c i - b i| ≤ 2*ε := by
  calc
    _ ≤ ∑ i, (c i + b i - 2*keep i) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact abs_le.mpr ⟨by linarith [hc i], by linarith [hb i]⟩
    _ ≤ _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
                      ← Finset.mul_sum, mc, mb]; linarith

/-! The deadline set is finite but probability masses may be arbitrary
    reals. Summation by parts removes all rationality requirements. -/
theorem cdf_test (f g w : ℕ → ℝ) (n : ℕ)
    (h : ∀ k, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, g i)
    (pos : ∀ i, 0 ≤ w i) (dec : Antitone w) :
    ∑ i ∈ range n, f i*w i ≤ ∑ i ∈ range n, g i*w i := by
  let d := fun i => f i - g i
  have neg : ∀ k, ∑ i ∈ range k, d i ≤ 0 := by
    intro k
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.mpr (h k)
  have aux : ∀ k, ∑ i ∈ range k, d i*w i ≤ (∑ i ∈ range k, d i)*w k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        _ ≤ ((∑ i ∈ range k, d i) + d k)*w k := by rw [add_mul]; linarith
        _ ≤ _ := by
          have q := neg (k+1)
          rw [Finset.sum_range_succ] at q
          exact mul_le_mul_of_nonpos_left (dec (Nat.le_succ k)) q
  have bound := (aux n).trans (mul_nonpos_of_nonpos_of_nonneg (neg n) (pos n))
  simp only [d, sub_mul, Finset.sum_sub_distrib] at bound
  exact sub_nonpos.mp bound

abbrev Law := ℕ → ℕ → ℝ

structure Visit where
  short : Law
  full : Law
  positive : ∀ t i, 0 ≤ short t i
  fullPos : ∀ t i, 0 ≤ full t i
  monotone : ∀ t s, t ≤ s → ∀ k,
    ∑ i ∈ range k, short s i ≤ ∑ i ∈ range k, short t i
  comparison : ∀ t k, ∑ i ∈ range k, short t i ≤ ∑ i ∈ range k, full t i

noncomputable def through (get : Visit → Law) (n : ℕ) (reward : ℕ → ℝ) :
    List Visit → ℕ → ℝ
  | [], t => reward t
  | v :: xs, t => ∑ i ∈ range n, get v t i * through get n reward xs i

/-- Composition of child kernels at real probabilities. For a deadline
    u use reward t = 1 if t ≤ u and 0 otherwise, with n = T+2. -/
theorem ordered_visits (xs : List Visit) (n : ℕ) (reward : ℕ → ℝ)
    (pos : ∀ i, 0 ≤ reward i) (decr : Antitone reward) :
    (∀ s, 0 ≤ through Visit.short n reward xs s) ∧
    Antitone (through Visit.short n reward xs) ∧
    ∀ s, through Visit.short n reward xs s ≤ through Visit.full n reward xs s := by
  induction xs with
  | nil => exact ⟨pos, decr, fun _ => le_rfl⟩
  | cons v xs ih =>
    obtain ⟨nn, d, cmp⟩ := ih
    refine ⟨fun s => Finset.sum_nonneg (fun i _ => mul_nonneg (v.positive s i) (nn i)),
      fun _ _ le => cdf_test _ _ _ _ (v.monotone _ _ le) nn d, ?_⟩
    intro t
    exact (cdf_test _ _ _ n (v.comparison t) nn d).trans
      (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cmp i) (v.fullPos t i)))

/-- A real mass can split at a tied value. The mass left at time i
    is the increase in the CDF clipped at 1-ε. -/
noncomputable def kept (F : ℕ → ℝ) (ε : ℝ) (i : ℕ) :=
  min (F (i+1)) (1-ε) - min (F i) (1-ε)

theorem keep_bounds {F : ℕ → ℝ} (h : Monotone F) (ε : ℝ) (i : ℕ) :
    0 ≤ kept F ε i ∧ kept F ε i ≤ F (i+1) - F i := by
  have hi := h (Nat.le_succ i)
  unfold kept
  constructor
  · exact sub_nonneg.mpr (min_le_min_right _ hi)
  · rcases le_total (F i) (1-ε) with lo | high
    · rw [min_eq_left lo]
      linarith [min_le_left (F (i+1)) (1-ε)]
    · rw [min_eq_right high, min_eq_right (high.trans hi)]
      linarith

theorem reset_cdf {F : ℕ → ℝ} {ε : ℝ} (zero : F 0 = 0) (h : ε ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, kept F ε i) + ε = min 1 (F n + ε) := by
  unfold kept
  rw [Finset.sum_range_sub (fun i => min (F i) (1-ε)), zero,
    min_eq_left (by linarith : 0 ≤ 1-ε), sub_zero]
  rcases le_total (F n) (1-ε) with lo | high
  · rw [min_eq_left lo, min_eq_right (by linarith : F n + ε ≤ 1)]
  · rw [min_eq_right high, min_eq_left (by linarith : 1 ≤ F n + ε)]
    ring

/-- Untruncated geometric summation of the child generating functions. -/
theorem pgf_step {p x : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑' k : ℕ, (1-p)*p^k*x^(k+1)) * (1-p*x) = (1-p)*x := by
  have lt : p*x < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hp hx') hp'
  have eq : (fun k : ℕ => (1-p)*p^k*x^(k+1)) =
      fun k : ℕ => ((1-p)*x)*(p*x)^k := by
    funext k
    rw [pow_succ, mul_pow]
    ring
  rw [eq, tsum_mul_left, (hasSum_geometric_of_lt_one (mul_nonneg hp hx) lt).tsum_eq,
    mul_assoc, inv_mul_cancel₀ (by linarith : 1-p*x ≠ 0), mul_one]

/-- For z in [0,1], g j denotes the generating function evaluated at
    z. Independence gives powers of g j conditional on the visit count. -/
theorem iterated_pgf {p r z : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hr : (1-p)*r = 1)
    (g : ℕ → ℝ) (base : g 0 = z) (bounds : ∀ j, 0 ≤ g j ∧ g j ≤ 1)
    (indep : ∀ j, g (j+1) = ∑' k : ℕ, (1-p)*p^k*(g j)^(k+1))
    (j : ℕ) : g j * (r^j*(1-z) + z) = z := by
  induction j with
  | zero => rw [base, pow_zero]; ring
  | succ j ih =>
    have h := pgf_step hp hp' (bounds j).1 (bounds j).2
    rw [← indep j] at h
    have lt : p*g j < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hp (bounds j).2) hp'
    apply mul_right_cancel₀ (show 1-p*g j ≠ 0 by linarith)
    rw [mul_right_comm, h, pow_succ]
    calc
      _ = (1-p)*r*(g j*r^j*(1-z)) + (1-p)*g j*z := by ring
      _ = _ := by rw [hr]; linarith

/-- One recursive comparison step including random first child,
    unbounded geometric length and the upper-tail reset. The fixed
    input t is strictly below the exclusive deadline u. -/
theorem recursive_comparison {p ε success : ℝ} {t u states B : ℕ}
    (hp : 0 ≤ p) (hp' : p < 1) (he : ε ≤ 1) (hu : t < u)
    (children : ℕ → ℕ → List Visit)
    (F : ℕ → ℝ) (zero : F 0 = 0)
    (f g : ℕ → ℝ)
    (hs : ∀ k, f k = (∑ i ∈ range B, through Visit.short states
        (fun x => if x < u then 1 else 0) (children k i) t) / B)
    (hg : ∀ k, g k = (∑ i ∈ range B, through Visit.full states
        (fun x => if x < u then 1 else 0) (children k i) t) / B)
    (prob : ∀ k, g k ≤ 1)
    (pre : F u = ∑' k : ℕ, (1-p)*p^k*g k)
    (le : success ≤ 1)
    (layer : success ≤ (∑' k : ℕ, (1-p)*p^k*f k) + ε) :
    success ≤ (∑ i ∈ range u, kept F ε i) + (if t < u then ε else 0) := by
  have comparison : ∀ k, 0 ≤ f k ∧ f k ≤ g k ∧ g k ≤ 1 := by
    intro k
    have test : Antitone (fun i : ℕ => if i < u then (1 : ℝ) else 0) := by
      intro x y xy
      dsimp only
      split_ifs <;> norm_num
      all_goals omega
    have each := fun i => ordered_visits (children k i) states _
      (fun _ => by split <;> norm_num) test
    refine ⟨?_, ?_, prob k⟩
    · rw [hs]
      exact div_nonneg (Finset.sum_nonneg (fun i _ => (each i).1 t)) (by positivity)
    · rw [hs, hg]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum
        (fun i _ => (each i).2.2 t)) (by positivity)
  rw [if_pos hu, reset_cdf zero he, pre]
  exact independent_comparison hp hp' f g comparison le layer

end FlowShop.CallFlows
