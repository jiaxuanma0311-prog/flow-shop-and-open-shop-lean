import Projection
import Mathlib.Tactic.LinearCombination
/-! The high/low transfer on arbitrary finite alphabets. We use unnormalized
subprobabilities, avoiding divisions by empty conditioning events. -/
namespace FlowShop.CurrentPaths.Reveal
open Real Finset
open FlowShop.Entropy (h tangent superadditive)
noncomputable section
variable {X : Type}

theorem pair_convex {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    fork (a+c) (b+d) ≤ fork a b + fork c d := by
  let u (i : Bool) : ℝ := if i then a else c
  let v (i : Bool) : ℝ := if i then b else d
  have z := fork_convex u v
    (fun i => by cases i <;> simp [u,ha,hc])
    (fun i => by cases i <;> simp [v,hb,hd])
  simpa [Fintype.sum_bool,u,v,add_comm] using z

/-- Swapping a time branch before a marked position branch can increase
the information charged to that position bit. All four continuations
can reveal their remaining bits adaptively. -/
inductive Refines : Reveal X → Reveal X → Prop
  /-- Allow two full trees with different binary representations of the same
  time partition. Both mass and charge comparisons have to be proved. -/
  | ordered (f c : Reveal X) (m : ∀ p, mass p f = mass p c)
      (bound : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → charge p c ≤ charge p f) : Refines f c
  | same (t : Reveal X) : Refines t t
  | step (a b c d : Reveal X) :
      Refines (node false (node true a b) (node true c d))
        (node true (node false a c) (node false b d))
  | branch (m : Bool) {a b c d : Reveal X} :
      Refines a b → Refines c d → Refines (node m a c) (node m b d)
  | trans {a b c : Reveal X} : Refines a b → Refines b c → Refines a c

theorem refine_monotone {p : X → ℝ} (nn : ∀ i, 0 ≤ p i) {f c : Reveal X}
    (refines : Refines f c) : mass p f = mass p c ∧ charge p c ≤ charge p f := by
  induction refines with
  | ordered _ _ m h => exact ⟨m p,h p nn⟩
  | same => exact ⟨rfl,le_rfl⟩
  | step a b c d =>
    simp only [charge,mass,if_true,Bool.false_eq_true,if_false,add_zero]
    exact ⟨by ring, by linarith [pair_convex (mass_nn nn a) (mass_nn nn b) (mass_nn nn c) (mass_nn nn d)]⟩
  | branch m x y a b =>
    simp only [charge,mass,a.1,b.1]
    exact ⟨trivial,add_le_add_right (add_le_add a.2 b.2) _⟩
  | trans _ _ a b => exact ⟨a.1.trans b.1, b.2.trans a.2⟩

variable [Fintype X]

def off (p : X → ℝ) := (∑ x, h (p x)) - h (∑ x, p x)

theorem two_gain {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    {t : Reveal X} (ft : full t) :
    0 ≤ charge p t + charge q t - charge (fun x => p x+q x) t ∧
    charge p t + charge q t - charge (fun x => p x+q x) t ≤
      off p + off q - off (fun x => p x+q x) := by
  let u (i : Bool) := if i then p else q
  have a := gain u (fun i x => by cases i <;> simp [u,hp,hq]) t
  unfold full at ft
  simpa only [Fintype.sum_bool,u,if_true,Bool.false_eq_true,if_false,ft,off] using a

theorem two_mix {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    {f c : Reveal X} (ff : full f) (fc : full c) :
    |G f c (fun x => p x + q x) - (G f c p + G f c q)| ≤
      off p + off q - off (fun x => p x+q x) := by
  have v := two_gain hp hq ff
  have w := two_gain hp hq fc
  unfold G
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem neg_entropy {a : ℝ} (ha : 0 ≤ a) : -1 ≤ h a := by
  have z := tangent ha (by norm_num : (0:ℝ)<1)
  rw [Real.log_one,mul_zero] at z
  linarith

theorem off_pair {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (one : ∑ x, (p x + q x) = 1) :
    off p + off q - off (fun x => p x+q x) ≤ 2 := by
  have z := sum_le_sum (s:=univ) (fun x _ => superadditive (hp x) (hq x))
  rw [sum_add_distrib] at z
  simp only [off,one,show h 1 = 0 by simp [h]]
  linarith [neg_entropy (sum_nonneg (s:=univ) fun i _ => hp i),
    neg_entropy (sum_nonneg (s:=univ) fun i _ => hq i)]

theorem off_scaled {p r q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (q1 : ∑ x, q x = 1) {z : ℝ} (zp : 0 < z) (decomp : ∀ x, p x+r x = z*q x)
    (lp : ∑ x, p x ≤ 1) :
    off p + off r - off (fun x => p x+r x) ≤ kl p q + 2 := by
  have pt (x : X) : h (p x) + h (r x) - h (p x+r x) ≤
      term (p x) (q x) - p x * log z := by
    have e := decomp x
    rcases (add_nonneg (hp x) (hr x)).eq_or_lt with h0|pos
    · have a : p x = 0 := by linarith [hr x,hp x]
      have b : r x = 0 := by linarith [hp x,hr x]
      simp [a,b,h,term]
    have hl : r x * log (r x) ≤ r x * log (p x+r x) := by
      rcases (hr x).eq_or_lt with e0|pos'
      · simp [← e0]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log pos' (by linarith [hp x])) pos'.le
    have hq : 0 < q x := pos_of_mul_pos_right (e ▸ pos : 0 < z*q x) zp.le
    unfold term h
    rw [e,Real.log_mul zp.ne' hq.ne'] at hl
    rw [add_mul,show log (p x+r x) = log z + log (q x) by rw [e,Real.log_mul zp.ne' hq.ne']]
    linarith
  have m := sum_le_sum (s:=univ) (fun x _ => pt x)
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul] at m
  have tot : ∑ x, (p x+r x) = z := by simp_rw [decomp]; rw [← mul_sum,q1,mul_one]
  have lin := tangent (sum_nonneg (s:=univ) fun x _ => hr x) zp
  have low := neg_entropy (sum_nonneg (s:=univ) fun x _ => hp x)
  simp only [off,kl,tot]
  rw [sum_add_distrib] at tot
  have w := congrArg (fun a => a * log z) tot
  simp only [add_mul] at w
  rw [show h z = z * log z by rfl]
  linarith


theorem high_point {x q q₀ z : ℝ} (hx : 0 ≤ x) (ac : 0 < x → 0 < q) (hq₀ : 0 < q₀)
    (zp : 0 < z) (ratio : q ≤ 13*z^2*q₀) (high : 0 < x → z*q ≤ x) :
    term x q₀ ≤ 3*term x q + x * log 13 := by
  rcases hx.eq_or_lt with h0|pos
  · simp [← h0,term_zero]
  have hq := ac pos
  have hl := Real.log_le_log (mul_pos zp hq) (high pos)
  have hb := Real.log_le_log hq ratio
  rw [Real.log_mul zp.ne' hq.ne'] at hl
  rw [Real.log_mul (by positivity) hq₀.ne', Real.log_mul (by norm_num) (pow_pos zp 2).ne',
    Real.log_pow] at hb
  norm_num at hb
  have L : log x-log q₀ ≤ 3*(log x-log q)+log 13 := by linarith
  unfold term h
  linarith [mul_le_mul_of_nonneg_left L hx]

theorem high_bound {p q q₀ : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq₀ : ∀ x, 0 < q₀ x) (ac : ∀ x, 0 < p x → 0 < q x)
    (p1 : ∑ x, p x ≤ 1) (one : ∑ x, q₀ x = 1) {z : ℝ} (zp : 0 < z)
    (ratio : ∀ x, q x ≤ 13*z^2*q₀ x) (high : ∀ x, 0 < p x → z*q x ≤ p x)
    {f c : Reveal X} (ff : full f) (ok : fair q₀ f) :
    G f c p ≤ 3*kl p q + log 13 + 1 := by
  have t := cost_bound p q₀ hp hq₀ f ok
  rw [ff,ff,ff,one,show ∀ a, term a 1 = h a by intro a; simp [term]] at t
  have hs := sum_le_sum (s:=univ) (fun x _ =>
    high_point (hp x) (ac x) (hq₀ x) zp (ratio x) (high x))
  rw [sum_add_distrib,← mul_sum,← sum_mul] at hs
  have bound := mul_le_mul_of_nonneg_right p1 (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 13))
  unfold G kl
  linarith [charge_nn hp c,neg_entropy (sum_nonneg (s:=univ) fun x _ => hp x)]

theorem low_bound {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (p1 : ∑ x, p x ≤ 1) (q1 : ∑ x, q x = 1) {z : ℝ} (zp : 0 < z)
    (low : ∀ x, p x ≤ z*q x)
    {f c : Reveal X} (ff : full f) (fc : full c) (rf : Refines f c) :
    G f c p ≤ z * G f c q + kl p q + 2 := by
  let r := fun x => z*q x - p x
  have nn : ∀ x, 0 ≤ r x := fun x => sub_nonneg.mpr (low x)
  have split : ∀ x, p x + r x = z * q x := fun x => by unfold r; ring
  have h₁ := (abs_le.mp ((two_mix hp nn ff fc).trans (off_scaled hp nn q1 zp split p1))).1
  rw [funext split] at h₁
  simp only [G,charge_scale] at h₁
  unfold G
  linarith [(refine_monotone nn rf).2]

/-- Extra information under a traversal law can be transferred from the
reference law with coefficient 3 on KL. The two pieces have disjoint
support, and their masses may be zero. -/
theorem transfer {p q q₀ : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hq₀ : ∀ x, 0 < q₀ x) (ac : ∀ x, 0 < p x → 0 < q x)
    (p1 : ∑ x, p x = 1) (q1 : ∑ x, q x = 1) (one : ∑ x, q₀ x = 1)
    {z : ℝ} (zp : 0 < z) (ratio : ∀ x, q x ≤ 13*z^2*q₀ x)
    {f c : Reveal X} (ff : full f) (fc : full c) (rf : Refines f c) (ok : fair q₀ f) :
    G f c p ≤ z * G f c q + 3 * kl p q + log 13 + 7 := by
  let l := fun x => if p x ≤ z*q x then p x else 0
  let u := fun x => if p x ≤ z*q x then 0 else p x
  have hl : ∀ x, 0 ≤ l x := by intro x; unfold l; split; exact hp x; exact le_rfl
  have hu : ∀ x, 0 ≤ u x := by intro x; unfold u; split; exact le_rfl; exact hp x
  have hsplit : (fun x => l x + u x) = p := by funext x; unfold l u; split <;> simp
  have one' : ∑ x, (l x + u x) = 1 := by rw [hsplit,p1]
  have ml := (abs_le.mp ((two_mix hl hu ff fc).trans (off_pair hl hu one'))).2
  rw [hsplit] at ml
  rw [sum_add_distrib] at one'
  have l1 : ∑ x, l x ≤ 1 := by linarith [sum_nonneg (s:=univ) fun x _ => hu x]
  have u1 : ∑ x, u x ≤ 1 := by linarith [sum_nonneg (s:=univ) fun x _ => hl x]
  have low : ∀ x, l x ≤ z*q x := by
    intro x; unfold l; split; assumption; exact mul_nonneg zp.le (hq x)
  have high : ∀ x, 0 < u x → z*q x ≤ u x := by
    intro x; unfold u; split; simp; exact fun _ => le_of_not_ge (by assumption)
  have la : ∀ x, 0 < l x → 0 < q x := by
    intro x; unfold l; split; exact ac x; simp
  have ua : ∀ x, 0 < u x → 0 < q x := by
    intro x; unfold u; split; simp; exact ac x
  have lo := low_bound hl l1 q1 zp low ff fc rf
  have hi := high_bound hu hq₀ ua u1 one zp ratio high (c:=c) ff ok
  have neg := logsum univ l q (fun x _ => hl x) (fun x _ => hq x) (fun x _ => la x)
  rw [q1,show ∀ a, term a 1 = h a by intro a; simp [term]] at neg
  have kn : -1 ≤ kl l q := (neg_entropy (sum_nonneg (s:=univ) fun x _ => hl x)).trans neg
  have split : kl l q + kl u q = kl p q := by
    unfold kl
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold l u
    split <;> simp [term_zero]
  linarith

end
end FlowShop.CurrentPaths.Reveal
