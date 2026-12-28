import JointOnly

namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Real
noncomputable section
variable {T : ℕ} {c : Config} {s a b : ℝ}
  (step : Word → Clock T → Clock T) (tr : Tree c Word s)

/-- The transform refers to the original gross count. In particular
    erasing a record does not change the quantity inside the exponential. -/
theorem laplace (t : Clock T) {q : ℝ} (hq : 0 < q) :
    (Tree.run step tr t).E (fun r => exp (-q*r.gross)) ≤ 1/(1+q*s) :=
  (Tree.stats step tr t).laplace q hq.le

private theorem scalar {W q : ℝ} (r : Trace Word T)
    (hq : 0 < q) (lo : 0 ≤ W) (hi : W ≤ 1) (v : r.size ≤ r.gross) :
    1 - W ≤ q*(r.gross - W*r.size) + exp (-q*r.gross) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-q*r.gross)) (sub_nonneg.mpr hi)
  have e := mul_le_of_le_one_left (exp_pos (-q*r.gross)).le (sub_le_self 1 lo)
  have z := mul_le_mul_of_nonneg_left v (mul_nonneg hq.le lo)
  linarith only [h.trans e,z]

variable (e : Law (Clock T)) (W : Clock T → Trace Word T → ℝ)

/-- A bound on the fraction of histories removed, even when W depends
    on both endpoints and the complete internal history. Only the
    support of the actual experiment matters. -/
theorem weighted_support (adv : ∀ x t, t ≤ step x t)
    (ok : ∀ i, let t := e.read i
      ∀ j, let r := (Tree.run step tr t).read j
        0 ≤ W t r ∧ W t r ≤ 1)
    (ha : 0 < a)
    (mass : s*(1-b) ≤ e.E (fun t => (Tree.run step tr t).E (fun r => W t r * r.size))) :
    1 - e.E (fun t => (Tree.run step tr t).E (W t)) ≤ a*b + 1/(1+a) := by
  let q := a/s
  have hq : 0 < q := div_pos ha tr.positive
  have qs : q*s = a := div_mul_cancel₀ a tr.positive.ne'
  have local_est (i : e.Ω) :
      let t := e.read i
      let p := Tree.run step tr t
      1 - p.E (W t) ≤ q*(s - p.E (fun r => W t r * r.size)) + 1/(1+a) := by
    intro t p
    have h : p.E (fun r => 1-W t r) ≤
        p.E (fun r => q*(r.gross - W t r * r.size) + exp (-q*r.gross)) := by
      apply p.mono
      intro j
      exact scalar _ hq (ok i j).1 (ok i j).2 (Tree.valid step adv tr t j).bounded
    have eq : p.E gross = s := (Tree.stats step tr t).first
    rw [Law.minus,Law.constE,Law.plus,Law.scale,Law.minus,eq] at h
    have L := laplace step tr t hq
    rw [qs] at L
    exact h.trans (add_le_add le_rfl L)
  have avg : e.E (fun t => 1 - (Tree.run step tr t).E (W t)) ≤
      e.E (fun t => q*(s - (Tree.run step tr t).E (fun r => W t r * r.size)) + 1/(1+a)) :=
    e.mono local_est
  rw [Law.minus,Law.constE,Law.plus,Law.scale,Law.minus,Law.constE,Law.constE] at avg
  refine avg.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ q*(s-s*(1-b)) := mul_le_mul_of_nonneg_left (sub_le_sub_left mass _) hq.le
    _ = q*s*b := by ring
    _ = a*b := by rw [qs]

theorem weighted (adv : ∀ x t, t ≤ step x t)
    (hn : ∀ t r, 0 ≤ W t r) (hu : ∀ t r, W t r ≤ 1)
    (ha : 0 < a)
    (mass : s*(1-b) ≤ e.E (fun t => (Tree.run step tr t).E (fun r => W t r * r.size))) :
    1 - e.E (fun t => (Tree.run step tr t).E (W t)) ≤ a*b + 1/a := by
  exact (weighted_support step tr e W adv (fun _ _ => ⟨hn _ _,hu _ _⟩) ha mass).trans
    (add_le_add le_rfl (one_div_le_one_div_of_le ha (by linarith : a ≤ 1+a)))

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.weighted
