import Entropy

/-! Appendix A.3. Finite decision trees with history-dependent reveal order.
Leaves are atoms of the observed variable, internal nodes are binary
partitions. Mark only branches where a position bit is charged. -/
namespace FlowShop.CurrentPaths
noncomputable section
open Real Finset
open FlowShop.Entropy (h tangent)
variable {Ω I : Type}

def term (x y : ℝ) := h x - x * log y

theorem term_zero (y : ℝ) : term 0 y = 0 := by simp [term,h]

theorem logsum (s : Finset Ω) (p q : Ω → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (ac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    term (∑ i ∈ s, p i) (∑ i ∈ s, q i) ≤ ∑ i ∈ s, term (p i) (q i) := by
  have nn := Finset.sum_nonneg hp
  rcases nn.eq_or_lt with e | pp
  · have z := (sum_eq_zero_iff_of_nonneg hp).mp e.symm
    rw [← e, term_zero, sum_eq_zero (fun i hi => by rw [z i hi, term_zero])]
  have qq : 0 < ∑ i ∈ s, q i := by
    by_contra qq
    have z : ∀ i ∈ s, p i = 0 := by
      intro i hi
      rcases (hp i hi).eq_or_lt with e|p'
      · exact e.symm
      exact False.elim (qq (Finset.sum_pos' hq ⟨i,hi,ac i hi p'⟩))
    exact pp.ne' (sum_eq_zero z)
  set a := ∑ i ∈ s, p i with ha
  set b := ∑ i ∈ s, q i with hb
  have step : ∀ i ∈ s, p i * log (a / b) + p i - q i * (a / b) ≤ term (p i) (q i) := by
    intro i hi
    rcases (hp i hi).eq_or_lt with e|pos
    · rw [← e, term_zero, zero_mul, zero_add]
      exact sub_nonpos.mpr (mul_nonneg (hq i hi) (div_pos pp qq).le)
    have r := ac i hi pos
    have l := tangent (hp i hi) (mul_pos r (div_pos pp qq))
    rw [Real.log_mul r.ne' (div_pos pp qq).ne'] at l
    unfold term
    linarith
  refine le_trans ?_ (Finset.sum_le_sum step)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,← ha,← hb,
      mul_div_cancel₀ a qq.ne',Real.log_div pp.ne' qq.ne']
  unfold term h
  linarith

theorem two_logsum {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ac : 0 < x → 0 < a) (bc : 0 < y → 0 < b) :
    term (x+y) (a+b) ≤ term x a + term y b := by
  let p := fun i : ℕ => if i = 0 then x else y
  let q := fun i : ℕ => if i = 0 then a else b
  have e := logsum (range 2) p q
    (fun i _ => by unfold p; split <;> assumption)
    (fun i _ => by unfold q; split <;> assumption)
    (fun i _ => by unfold p q; split <;> assumption)
  simpa [sum_range_succ,p,q] using e

def fork (a b : ℝ) := h a + h b - h (a+b) + (a+b) * log 2

theorem scaled_h (a b : ℝ) : h (a*b) = a * h b + h a * b := by
  by_cases ha : a = 0
  · simp [ha,h]
  by_cases hb : b = 0
  · simp [hb,h]
  unfold h
  rw [Real.log_mul ha hb]
  ring

theorem fork_scale (a x y : ℝ) : fork (a*x) (a*y) = a*fork x y := by
  unfold fork
  rw [← mul_add, scaled_h, scaled_h, scaled_h]
  ring

theorem fork_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ fork x y := by
  have t := two_logsum hx hy (a:=1) (b:=1) zero_le_one zero_le_one
    (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  simp only [term,Real.log_one,mul_zero,sub_zero,one_add_one_eq_two] at t
  unfold fork
  linarith

variable [Fintype I]

theorem fork_convex (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    fork (∑ i, p i) (∑ i, q i) ≤ ∑ i, fork (p i) (q i) := by
  have pos : ∀ i, 0 ≤ p i + q i := fun i => add_nonneg (hp i) (hq i)
  have l := logsum univ p (fun i => p i+q i)
    (fun i _ => hp i) (fun i _ => pos i) (fun i _ a => add_pos_of_pos_of_nonneg a (hq i))
  have r := logsum univ q (fun i => p i+q i)
    (fun i _ => hq i) (fun i _ => pos i) (fun i _ a => add_pos_of_nonneg_of_pos (hp i) a)
  rw [sum_add_distrib] at l r
  have step : ∀ x y, fork x y = term x (x+y) + term y (x+y) + (x+y)*log 2 := by
    intro x y
    unfold fork term h; ring
  simp only [step,sum_add_distrib,← sum_mul]
  linarith

inductive Reveal (X : Type) where
  | atom (x : X)
  | node (mark : Bool) (l r : Reveal X)

namespace Reveal

def mass (p : Ω → ℝ) : Reveal Ω → ℝ
  | atom x => p x
  | node _ l r => mass p l + mass p r

def charge (p : Ω → ℝ) : Reveal Ω → ℝ
  | atom _ => 0
  | node b l r => charge p l + charge p r + (if b then fork (mass p l) (mass p r) else 0)

def fair (q : Ω → ℝ) : Reveal Ω → Prop
  | atom _ => True
  | node b l r => fair q l ∧ fair q r ∧ (b = true → mass q l = mass q r)

theorem mass_nn {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (t : Reveal Ω) : 0 ≤ mass p t := by
  induction t with
  | atom x => exact hp x
  | node b l r a d => exact add_nonneg a d

theorem mass_pos {p : Ω → ℝ} (hp : ∀ i, 0 < p i) (t : Reveal Ω) : 0 < mass p t := by
  induction t with
  | atom x => exact hp x
  | node b l r a d => exact add_pos a d

theorem mass_scale (p : Ω → ℝ) (w : ℝ) (t : Reveal Ω) :
    mass (fun x => w * p x) t = w * mass p t := by
  induction t with
  | atom x => rfl
  | node b l r a d => rw [mass,mass,a,d,mul_add]

theorem charge_scale (p : Ω → ℝ) (w : ℝ) (t : Reveal Ω) :
    charge (fun x => w * p x) t = w * charge p t := by
  induction t with
  | atom x => simp [charge]
  | node b l r a d =>
    cases b <;> simp [charge,a,d,mass_scale,fork_scale,mul_add]

theorem mass_sum (p : I → Ω → ℝ) (t : Reveal Ω) :
    mass (fun x => ∑ i, p i x) t = ∑ i, mass (p i) t := by
  induction t with
  | atom x => simp [mass]
  | node b l r a d => simp [mass,a,d,sum_add_distrib]

theorem gain (p : I → Ω → ℝ) (hp : ∀ i x, 0 ≤ p i x) (t : Reveal Ω) :
    0 ≤ (∑ i, charge (p i) t) - charge (fun x => ∑ i, p i x) t ∧
    (∑ i, charge (p i) t) - charge (fun x => ∑ i, p i x) t ≤
      (∑ i, (mass (fun x => h (p i x)) t - h (mass (p i) t))) -
      (mass (fun x => h (∑ i, p i x)) t - h (mass (fun x => ∑ i, p i x) t)) := by
  induction t with
  | atom x => simp [mass,charge]
  | node b l r a d =>
    let u := fun i => mass (p i) l
    let v := fun i => mass (p i) r
    have zero := fork_convex u v (fun i => mass_nn (hp i) l) (fun i => mass_nn (hp i) r)
    have add : (∑ i, fork (u i) (v i)) - fork (∑ i, u i) (∑ i, v i) =
        (∑ i, h (u i)) + (∑ i, h (v i)) - (∑ i, h (u i + v i))
        - h (∑ i, u i) - h (∑ i, v i) + h ((∑ i, u i) + (∑ i, v i)) := by
      simp only [fork,sum_add_distrib,sum_sub_distrib,← sum_mul]
      ring
    dsimp [u,v] at add zero
    simp only [mass_sum p,sum_sub_distrib] at a d
    cases b <;> simp only [charge,mass,Bool.false_eq_true,if_false,if_true,
      add_zero,mass_sum p,sum_add_distrib,sum_sub_distrib] <;>
      constructor <;> linarith

theorem cost_bound (p q : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (t : Reveal Ω) (ok : fair q t) :
    charge p t ≤ mass (fun x => term (p x) (q x)) t - term (mass p t) (mass q t) := by
  induction t with
  | atom x => simp [charge,mass]
  | node b l r a d =>
    obtain ⟨hl,hr,eq⟩ := ok
    have lq := mass_pos hq l
    have rq := mass_pos hq r
    have step : (if b then fork (mass p l) (mass p r) else 0) ≤
        term (mass p l) (mass q l) + term (mass p r) (mass q r) -
        term (mass p l + mass p r) (mass q l + mass q r) := by
      cases b
      · exact sub_nonneg.mpr (two_logsum (mass_nn hp l) (mass_nn hp r)
          lq.le rq.le (fun _ => lq) (fun _ => rq))
      · simp only [if_true,term,fork,eq rfl,← two_mul,Real.log_mul (by norm_num : (2:ℝ)≠0) rq.ne']
        exact le_of_eq (by ring)
    simp only [charge,mass]
    linarith [a hl,d hr]

variable [Fintype Ω]
def full (t : Reveal Ω) := ∀ p, mass p t = ∑ x, p x

def G (fine coarse : Reveal Ω) (p : Ω → ℝ) := charge p fine - charge p coarse

def kl (p q : Ω → ℝ) := ∑ x, term (p x) (q x)

omit [Fintype Ω] in
theorem charge_nn {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (t : Reveal Ω) : 0 ≤ charge p t := by
  induction t with
  | atom x => exact le_rfl
  | node b l r a d =>
    simp only [charge]
    exact add_nonneg (add_nonneg a d)
      (by split; exact fork_nn (mass_nn hp l) (mass_nn hp r); exact le_rfl)

theorem G_bound {p q : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (p1 : ∑ x, p x = 1) (q1 : ∑ x, q x = 1) {fine coarse : Reveal Ω}
    (a : full fine) (ok : fair q fine) :
    G fine coarse p ≤ kl p q := by
  have s := cost_bound p q hp hq fine ok
  rw [a,a,a,p1,q1] at s
  rw [show term 1 1 = 0 by simp [term,h],sub_zero] at s
  exact (sub_le_self _ (charge_nn hp coarse)).trans s

def mix (w : I → ℝ) (p : I → Ω → ℝ) (x : Ω) := ∑ i, w i * p i x

theorem mix_one (w : I → ℝ) (p : I → Ω → ℝ)
    (w1 : ∑ i, w i = 1) (p1 : ∀ i, ∑ x, p i x = 1) :
    ∑ x, mix w p x = 1 := by
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,p1,mul_one,w1]

theorem weighted_gain (w : I → ℝ) (p : I → Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i x, 0 ≤ p i x)
    (w1 : ∑ i, w i = 1) (p1 : ∀ i, ∑ x, p i x = 1)
    (t : Reveal Ω) (ok : full t) :
    0 ≤ (∑ i, w i * charge (p i) t) - charge (mix w p) t ∧
    (∑ i, w i * charge (p i) t) - charge (mix w p) t ≤
      ∑ i, w i * kl (p i) (mix w p) := by
  have e := gain (fun i x => w i * p i x) (fun i x => mul_nonneg (hw i) (hp i x)) t
  unfold full at ok
  have eqmix : (fun x => ∑ i, w i * p i x) = mix w p := rfl
  simp only [charge_scale,eqmix,ok,mix_one w p w1 p1,← mul_sum,p1,mul_one] at e
  have fixRow (i : I) :
      (∑ x, h (w i * p i x)) - h (w i) = w i * ∑ x, h (p i x) := by
    simp only [scaled_h,sum_add_distrib,← mul_sum,p1,mul_one,add_sub_cancel_right]
  simp_rw [fixRow] at e
  refine ⟨e.1,e.2.trans ?_⟩
  have m :
      ∑ i, w i * (∑ x, p i x * log (mix w p x)) = ∑ x, h (mix w p x) := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,h,mix]
  simp only [kl,term,sum_sub_distrib,mul_sub]
  rw [m]
  simp [mix,h]

theorem adaptive_mixture (w : I → ℝ) (p : I → Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i x, 0 ≤ p i x)
    (w1 : ∑ i, w i = 1) (p1 : ∀ i, ∑ x, p i x = 1)
    {fine coarse : Reveal Ω} (f : full fine) (c : full coarse) :
    |G fine coarse (mix w p) - ∑ i, w i * G fine coarse (p i)| ≤
      ∑ i, w i * kl (p i) (mix w p) := by
  obtain ⟨c₀,c₁⟩ := weighted_gain w p hw hp w1 p1 coarse c
  obtain ⟨f₀,f₁⟩ := weighted_gain w p hw hp w1 p1 fine f
  simp only [G,mul_sub,sum_sub_distrib]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Reveal
end
end FlowShop.CurrentPaths
