import JointPoint
namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset
noncomputable section
variable {T : ℕ} {c : Config} {l s : ℝ}
abbrev Run (T : ℕ) := Trace Word T
def pay (V : Clock T → ℝ) (t : Clock T) (r : Run T) :=
  min r.gross (r.lost + (V r.out - V t))

variable (V : Clock T → ℝ)
theorem plus (t : Clock T) (a b : Run T) :
    pay V t a + pay V a.out b ≤ pay V t (append a b) := by
  unfold pay
  rw [lost_add]
  apply le_min
  · exact add_le_add (min_le_left _ _) (min_le_left _ _)
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (by simp [append];ring)

theorem reset (t : Clock T) (p : Law (Run T)) (c : Config) (f : Bool) :
    p.E (pay V t) ≤ (correct c f t p).E (pay V t) := by
  cases f
  · exact le_rfl
  simp only [correct,↓reduceIte,Law.trimE]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro i _
  apply mul_nonneg (FlowShop.ResetKernel.nonneg p.nn p.norm c.nn c.cap _)
  apply sub_nonneg.mpr
  have z : pay V t (erase t (p.read i)) = (p.read i).gross := by
    simp [pay,lost,Trace.erase,size]
  rw [z]
  exact min_le_left _ _

theorem seq_le (t : Clock T) (p : Law (Run T)) (q : Clock T → Law (Run T)) :
    p.E (pay V t) + p.E (fun u => (q u.out).E (pay V u.out)) ≤ (seq p q).E (pay V t) := by
  rw [seqE,←Law.plus]
  apply Law.mono
  intro i
  let a := p.read i
  have key : (q a.out).E (fun _ => pay V t a) = pay V t a := Law.constE _ _
  exact le_trans (le_of_eq (congrArg (fun r => r+(q a.out).E (pay V a.out)) key.symm))
    ((le_of_eq (Law.plus _ _ _).symm).trans (Law.mono _ (fun _ => plus V t _ _)))

def bill (step : Word → Clock T → Clock T) (tr : Tree c Word s) (e : Law (Clock T)) :=
  e.E (fun t => (Tree.run step tr t).E (pay V t)) / s

variable (step : Word → Clock T → Clock T)
theorem add_bill (small : c.β ≤ 1/4) (a : Tree c Word l) (b : Tree c Word s)
    (e : Law (Clock T)) (rel : (1+2*c.β)*l = s) (f : Bool) :
    (bill V step a e + bill V step b (right c small e (Tree.run step a)))/2 ≤
      bill V step (.node rel f a b) e := by
  let p := Tree.run step a
  let q := Tree.run step b
  let v := fun t => (q t).E (pay V t)
  have pt (t : Clock T) :
      (1+2*c.β)*(p t).E (pay V t) + rightIn c p v t ≤
        2*(correct c f t (branch c t (p t) q)).E (pay V t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (reset V t (branch c t (p t) q) c f) (by norm_num))
    rw [branch,Law.forkE]
    unfold rightIn after v
    linarith [mul_le_mul_of_nonneg_left (seq_le V t (p t) q) c.lo]
  have h := e.mono (f:=fun t => (1+2*c.β)*(p t).E (pay V t) + rightIn c p v t)
    (g:=fun t => 2*(correct c f t (branch c t (p t) q)).E (pay V t)) (fun _ => pt _)
  rw [Law.plus,Law.scale,Law.scale] at h
  unfold bill
  rw [right_E]
  simp only [Tree.run]
  apply (le_div_iff₀ b.positive).mpr
  have eq (x : ℝ) : x/l*s = (1+2*c.β)*x := by
    rw [←rel];field_simp [a.positive.ne'];ring
  rw [div_mul_eq_mul_div,add_mul,eq,div_mul_cancel₀ _ b.positive.ne']
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_comm _ (2:ℝ)];exact h)

theorem pay_pos (mono : Monotone V)
    (t : Clock T) {r : Run T} (vr : Valid step t r) : 0 ≤ pay V t r := by
  have z : 0 ≤ r.size := by simp [size]
  exact le_min (z.trans vr.bounded) (add_nonneg (sub_nonneg.mpr vr.bounded)
    (sub_nonneg.mpr (mono vr.later)))

theorem nn (mono : Monotone V) (adv : ∀ x t, t ≤ step x t)
    (tr : Tree c Word s) (e : Law (Clock T)) : 0 ≤ bill V step tr e := by
  refine div_nonneg ?_ tr.positive.le
  exact sum_nonneg fun i _ => mul_nonneg (e.nn i) (sum_nonneg fun j _ =>
    mul_nonneg ((Tree.run step tr _).nn j) (pay_pos V step mono _ (Tree.valid step adv tr _ j)))
end
end FlowShop.CurrentPaths.Joint.Cross
