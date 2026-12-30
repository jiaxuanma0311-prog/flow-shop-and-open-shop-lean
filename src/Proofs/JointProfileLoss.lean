import JointProfileTest
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {a} {p : Clock T → Law (Trace Word T)}
theorem Inside.exit_error (h : Inside a d j w m e W) (hw : GoodWeight W) :
    ∑ i, |Z a d w i - law (finish e (walk a d j w m)) id i| ≤
      2*(d*(2*a.cfg.η)) + missing a d w := by
  let x := Z a d w
  let y := law (finish e (walk a d j w m)) id
  let f := fun i => if y i ≤ x i then (1:ℝ) else 0
  have test := h.le_test hw f (by intro; unfold f;split <;>norm_num)
    (by intro;unfold f;split <;>norm_num)
  have rel (i) : |x i - y i| = 2*(f i*x i - f i*y i) - (x i - y i) := by
    unfold f
    split
    · next le => rw [abs_of_nonneg (sub_nonneg.mpr le)];ring
    · next gt => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge gt))];ring
  change ∑ i, |x i - y i| ≤ _
  simp only [rel,sum_sub_distrib,←mul_sum]
  unfold x y
  rw [h.total_Z,law_total]
  linarith only [test]

def kept (e : Law (Clock T)) (p : Clock T → Law (Trace Word T)) (W : Weight T) :=
  e.E (fun t => (p t).E (W t))
def jumps (e : Law (Clock T)) (p : Clock T → Law (Trace Word T)) (W : Weight T) (i : Clock T) :=
  weigh e p W (fun t r => ind id i t - ind id i r.out)

theorem jumps_error (hw : GoodWeight W) (e : Law (Clock T))
    (p : Clock T → Law (Trace Word T)) :
    ∑ i, |jumps e p W i - (law e id i - law (finish e p) id i)| ≤ 2*(1-kept e p W) := by
  let a := fun (i : Clock T) => weigh e p W (fun t _ => ind id i t)
  let b := fun (i : Clock T) => weigh e p W (fun _ r => ind id i r.out)
  have eq (i : Clock T) : jumps e p W i = a i - b i := by
    simp only [jumps,a,b,weigh,mul_sub,Law.minus]
  have atMost (i : Clock T) : a i ≤ law e id i := by
    apply Law.mono
    intro u
    apply le_trans _ ((p (e.read u)).constE _).le
    apply Law.mono
    intro v
    exact mul_le_of_le_one_left (by dsimp only [ind];split <;>norm_num) (hw.2 _ _)
  have endMost (i : Clock T) : b i ≤ law (finish e p) id i := by
    rw [end_eq]
    apply Law.mono
    intro u
    apply Law.mono
    intro v
    exact mul_le_of_le_one_left (by dsimp only [ind];split <;>norm_num) (hw.2 _ _)
  have massA : ∑ i, a i = kept e p W := by
    simp only [a,weigh,Law.interchange,←mul_sum,kept]
    simp [ind]
  have massB : ∑ i, b i = kept e p W := by
    simp only [b,weigh,Law.interchange,←mul_sum,kept]
    simp [ind]
  apply le_trans (b := ∑ i, ((law e id i - a i)+(law (finish e p) id i - b i)))
  · apply sum_le_sum
    intro i _
    rw [eq,abs_le]
    constructor <;> linarith only [atMost i,endMost i]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,massA,massB,law_total,law_total]
  exact le_of_eq (by ring)

end
end FlowShop.CurrentPaths.Joint.Survival
