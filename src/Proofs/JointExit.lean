import JointRecords
import Contraction
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace FlowShop.ResetKernel
noncomputable section
variable {T : ℕ} {X Z : Type}
def after (q : Clock T → Law (Trace X T)) (f : Clock T → ℝ) (t : Clock T) :=
  (q t).E (fun u => f u.out)
def rightIn (c : Config) (p : Clock T → Law (Trace X T))
    (f : Clock T → ℝ) (t : Clock T) :=
  (1-2*c.β)*f t + 2*c.β*after p f t

theorem input_mix (c : Config) (p : Clock T → Law (Trace X T))
    (f : Clock T → ℝ) (t : Clock T) :
    (1/2-c.β)*f t + c.β*after p f t = 1/2 * rightIn c p f t := by
  unfold rightIn; ring

theorem last_child (c : Config) (p q : Clock T → Law (Trace X T))
    (f : Clock T → ℝ) (t : Clock T) :
    (branch c t (p t) q).E (fun u => f u.out) =
      (after p f t + rightIn c p (after q f) t)/2 := by
  rw [branch,Law.forkE,seqE]
  simp only [append,rightIn,after]
  ring

theorem correction (c : Config) (flag : Bool) (t : Clock T)
    (p : Law (Trace X T)) (f : Clock T → ℝ) (bd : ∀ i, |f i| ≤ 1) :
    (correct c flag t p).E (fun u => f u.out) - p.E (fun u => f u.out) ≤ 2*c.η := by
  cases flag
  · simp only [correct,Bool.false_eq_true,↓reduceIte,sub_self]
    exact mul_nonneg (by norm_num) c.nn
  simp only [correct,↓reduceIte,Law.trimE,add_sub_cancel_left]
  let y (i : p.Ω) := (p.read i).out
  have eq : ∑ i, weight p.w y c.η (i,true) = c.η :=
    (hasSum_fintype _).unique (reset_branch (y:=y) p.nn p.norm c.nn c.cap)
  calc
    _ ≤ ∑ i, weight p.w y c.η (i,true) * 2 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (FlowShop.ResetKernel.nonneg p.nn p.norm c.nn c.cap _)
      change f t - f (y i) ≤ 2
      linarith [(abs_le.mp (bd t)).2,(abs_le.mp (bd (y i))).1]
    _ = _ := by rw [← sum_mul,eq,mul_comm]

variable [Fintype Z] [DecidableEq Z]
def ind (h : Clock T → Z) (z : Z) (t : Clock T) : ℝ := if h t = z then 1 else 0
def endLaw (e : Law (Clock T)) (q : Clock T → Law (Trace X T)) (h : Clock T → Z) (z : Z) :=
  e.E (after q (ind h z))

omit [Fintype Z] in
theorem end_nn (e : Law (Clock T)) (q : Clock T → Law (Trace X T)) (h : Clock T → Z)
    (z : Z) : 0 ≤ endLaw e q h z := by
  unfold endLaw after
  refine sum_nonneg (fun i _ => mul_nonneg (e.nn i) (sum_nonneg
    fun j _ => mul_nonneg ((q _).nn j) ?_))
  simp only [ind]
  split <;> norm_num

theorem test_eq (e : Law (Clock T)) (q : Clock T → Law (Trace X T))
    (h : Clock T → Z) (f : Z → ℝ) :
    ∑ i, f i * endLaw e q h i = e.E (after q (fun t => f (h t))) := by
  simp only [endLaw,after,← Law.scale,Law.interchange]
  simp [ind]
  rfl

theorem reset_L1 (e : Law (Clock T)) (q : Clock T → Law (Trace X T))
    (h : Clock T → Z) (c : Config) (flag : Bool) :
    let r := fun t => correct c flag t (q t)
    ∑ i, |endLaw e r h i - endLaw e q h i| ≤ 2*c.η := by
  intro r
  let f := fun i => if endLaw e r h i - endLaw e q h i < 0 then (-1:ℝ) else 1
  have bd (i) : |f (h i)| ≤ 1 := by unfold f; split <;> norm_num
  have eq (i) : |endLaw e r h i - endLaw e q h i| =
      f i * endLaw e r h i - f i * endLaw e q h i := by
    unfold f; split
    · next lt => rw [abs_of_neg lt]; ring
    · next ge => rw [abs_of_nonneg (le_of_not_gt ge)]; ring
  simp only [eq,sum_sub_distrib,test_eq]
  rw [← Law.minus]
  exact (e.mono (g:=fun _ => 2*c.η) (fun i =>
    correction c flag (e.read i) (q _) _ bd)).trans_eq (e.constE _)
end
end FlowShop.CurrentPaths.Joint.Endpoints

