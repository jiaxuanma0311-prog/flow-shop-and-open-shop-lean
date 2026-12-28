import JointProfilesFlow
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j m : ℕ} {w : Word} {a : Sample (Fin (2^D)) T}
    {e : Law (Clock T)} {W : Weight T}


variable {p : Clock T → Law (Trace Word T)}

theorem weigh_plus (e : Law (Clock T)) (p : Clock T → Law (Trace Word T)) (W f g : Weight T) :
    weigh e p W f + weigh e p W g = weigh e p W (fun i r => f i r + g i r) := by
  simp only [weigh,mul_add,Law.plus]

theorem weigh_sum (e : Law (Clock T)) (p : Clock T → Law (Trace Word T))
    (W : Weight T) (N : ℕ) (f : ℕ → Weight T) :
    (∑ t ∈ range N, weigh e p W (f t)) =
      weigh e p W (fun i r => ∑ t ∈ range N, f t i r) := by
  simp only [weigh,mul_sum,Law.interchange]

theorem weigh_bound (e : Law (Clock T)) (p : Clock T → Law (Trace Word T))
    (hw : GoodWeight W) {f : Weight T} {b : ℝ} (nn : 0 ≤ b)
    (le : ∀ i r, f i r ≤ b) :
    weigh e p W f ≤ b := by
  apply le_trans _ (e.constE b).le
  apply e.mono
  intro i
  apply le_trans _ ((p (e.read i)).constE b).le
  apply Law.mono
  intro z
  exact (mul_le_mul_of_nonneg_left (le _ _) (hw.1 _ _)).trans
    (mul_le_of_le_one_left nn (hw.2 _ _))

theorem slot_nn (u i : Clock T) : 0 ≤ ind id i u := by
  unfold ind
  split <;> norm_num

theorem slot_sum (u : Clock T) :
    (∑ t ∈ range (T+1), ind id (atSlot T t) u) ≤ 1 := by
  apply le_trans (slot_le (fun i => ind id i u) (slot_nn u))
  simp [ind]

def slotWeight (t : ℕ) : Weight T := fun i r =>
  ind id (atSlot T t) i + ind id (atSlot T t) r.out

theorem slots_bound (e : Law (Clock T)) (p : Clock T → Law (Trace Word T))
    (hw : GoodWeight W) :
    (∑ t ∈ range (T+1), weigh e p W (slotWeight t)) ≤ 2 := by
  rw [weigh_sum]
  apply weigh_bound e p hw (by norm_num)
  intro i r
  simp only [slotWeight,sum_add_distrib]
  linarith only [slot_sum i,slot_sum r.out]

theorem Inside.delta_le (h : Inside a d j w m e W) (hw : GoodWeight W)
    (t : ℕ) (ht : t ≤ T) :
    |X a d w (t+1) - X a d w t| ≤
      (a.S/Forest.cap a.cfg j) * weigh e (walk a d j w m) W (slotWeight t) := by
  have pos := (div_pos a.sp (positive a.cfg j)).le
  rw [h.X_delta t ht,abs_mul,abs_of_nonneg pos]
  apply mul_le_mul_of_nonneg_left _ pos
  let A : Weight T := fun i _ => ind id (atSlot T t) i
  let B : Weight T := fun _ r => ind id (atSlot T t) r.out
  let P := walk a d j w m
  unfold slotWeight
  rw [←weigh_diff e P W A B,←weigh_plus e P W A B]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [weigh_nn hw e P (f:=B) (fun _ _ => slot_nn _ _)],
     by linarith [weigh_nn hw e P (f:=A) (fun _ _ => slot_nn _ _)]⟩

/-- Sum endpoint masses before dropping infinity. Each history contributes
at most one initial and one terminal slot, including erased histories. -/
theorem Inside.X_variation (h : Inside a d j w m e W) (hw : GoodWeight W) :
    (∑ t ∈ range (T+1), |X a d w (t+1) - X a d w t|) ≤
      2*a.S / Forest.cap a.cfg j := by
  apply (sum_le_sum (s:=range (T+1)) (fun t ht =>
      h.delta_le hw t (Nat.le_of_lt_succ (mem_range.mp ht)))).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (slots_bound e (walk a d j w m) hw)
    (div_pos a.sp (positive a.cfg j)).le).trans
  exact le_of_eq (by ring)

end
end FlowShop.CurrentPaths.Joint.Survival
