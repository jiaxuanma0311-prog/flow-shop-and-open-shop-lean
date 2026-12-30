import JointCrossTest
namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset
noncomputable section
variable {T : ℕ} {c : Config} {d j a : ℕ} {w : Word} {b : ℕ → Bool}
    {step : Word → Clock T → Clock T} {L : ℝ} {V : Clock T → ℝ} {h : Bin T}
    {u : Test T} {e : Law (Clock T)}
theorem smooth (adv : ∀ x t, t ≤ step x t) (mono : Monotone V)
    (hit : Detect V h (Forest.cap c j*L)) (lp : 0 < L)
    (g : Test T) (gn : ∀ x t, 0 ≤ g x t) (gu : ∀ x t, g x t ≤ 1)
    (mean : ∀ t, (uniform d w).E (fun x => g x t) = 1/2)
    (below : Below u d w (emit step (grow c b d j w a) e) (Forest.cap c j)) :
    gain u d w (fun x t => g x (h t)) ≤
      1/2 + bill V step (grow c b d j w a) e + 2/L := by
  let tr := grow c b d j w a
  let s := Forest.cap c j
  have sp : 0 < s := positive _ _
  have one (t : Clock T) :
      (Tree.run step tr t).E (probe g h) ≤
        s*(1/2)+(Tree.run step tr t).E (pay V t) + s*(2/L) := by
    let p := Tree.run step tr t
    have pt := p.mono (f:=probe g h)
      (g:=fun r => r.count (fun i => g i.x (h t)) + pay V t r + (1/(s*L))*r.gross^2)
      (fun i => (tested adv mono hit sp lp g gn gu (Tree.valid step adv tr t i)).trans_eq
        (by dsimp;rw [one_div,div_eq_inv_mul]))
    rw [Law.plus,Law.plus,Law.scale] at pt
    have first := grow_measure c b step (fun i => g i (h t)) (fun i => gn _ _) d j w a t
    rw [mean] at first
    have second := (Tree.stats step tr t).second
    apply pt.trans
    apply add_le_add (add_le_add first le_rfl)
    apply (mul_le_mul_of_nonneg_left second (show 0 ≤ 1/(s*L) by positivity)).trans
    change (1/(s*L)) * (2*s^2) ≤ s*(2/L)
    exact le_of_eq (by field_simp; ring)
  have y := e.mono (f:=fun t => (Tree.run step tr t).E (probe g h))
    (g:=fun t => s*(1/2)+(Tree.run step tr t).E (pay V t) + s*(2/L)) (fun _ => one _)
  rw [Law.plus,Law.plus,Law.constE,Law.constE] at y
  have start := below (fun x t => g x (h t)) (fun _ _ => gn _ _)
  rw [emit,Law.bindE] at start
  apply le_of_mul_le_mul_left _ sp
  rw [bill,mul_add,mul_add,mul_div_cancel₀ _ sp.ne']
  exact start.trans y
end
end FlowShop.CurrentPaths.Joint.Cross
