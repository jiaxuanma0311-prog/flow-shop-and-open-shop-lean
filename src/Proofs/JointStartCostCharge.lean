import JointStartCost
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
open FlowShop.Entropy (phi)
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {e : Law (Clock T)} {W : Weight T}
  (a : Sample (Fin (2^D)) T)


/-- Under a singleton suffix, the conditional measure is the scaled
    corresponding row of the read matrix. -/
theorem Z_leaf (w : Word) (i : Clock T) (hi : i.val < T+1) :
    Z a 0 w i = (2:ℝ)^D * a.F (a.label w,i) := by
  have last : i ≠ Fin.last (T+1) := fun e => by rw [e] at hi; exact lt_irrefl _ hi
  have tests : (fun z : Tick Word T => if a.label z.x = a.label w then ind id i z.b else 0)
      = a.hits (a.label w) i := by
    funext z
    simp [Sample.hits,ind,ite_and]
  simp only [Z,part,uniform,Law.ptE,atom,tests,Sample.F,if_neg last,add_zero,Sample.raw,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem X_leaf (w : Word) (i : ℕ) :
    X a 0 w (i+1) = Occupancy.u a (a.label w) i := by
  simp only [X,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,part,uniform,Law.ptE,atom,
    ← mul_assoc,mul_div_cancel₀ _ a.sp.ne']
  rfl

theorem no_initial (strict : ∀ x t, (a.step x t).val < T+1 → t < a.step x t)
    (i : Fin (2^D)) (u : Clock T) (h : u.val = 0) : a.F (i,u) = 0 := by
  refine (a.nn _).eq_or_lt.resolve_right ?_ |>.symm
  intro p
  have pos : 0 < u.val := a.support (fun _ t => 0 < t.val)
    (fun w t ht => lt_of_le_of_lt (Nat.zero_le t.val) (strict w t ht)) (i,u) p
    (by change u.val < T+1; omega)
  omega

theorem slot_charge (strict : ∀ x t, (a.step x t).val < T+1 → t < a.step x t)
    (w : Word) (t : ℕ) (ht : t < T+1) :
    Z a 0 w (atSlot T t) * phi (1+X a 0 w t) (1+X a 0 w (t+1)) =
      (2:ℝ)^D * Occupancy.charge a (a.label w,atSlot T t) := by
  have val : (atSlot T t).val = t := atSlot_val ht.le
  rw [Z_leaf a w _ (val.trans_lt ht),X_leaf,Occupancy.charge]
  simp only [val,if_pos ht]
  cases t with
  | zero => rw [no_initial a strict _ _ val,mul_zero,zero_mul,zero_mul,mul_zero]
  | succ t => rw [X_leaf,Nat.add_sub_cancel,mul_assoc]

theorem pot_leaf (strict : ∀ x t, (a.step x t).val < T+1 → t < a.step x t) (w : Word) :
    pot a 0 w = (2:ℝ)^D * ∑ i, Occupancy.charge a (a.label w,i) := by
  have rest : ∑ t ∈ range (T+1), Occupancy.charge a (a.label w,atSlot T t) =
       ∑ i, Occupancy.charge a (a.label w,i) := by
    have inj : Set.InjOn (atSlot T) ↑(range (T+1)) := by
      intro i hi j hj e
      have s := congrArg Fin.val e
      rwa [atSlot_val (mem_range.mp hi).le,atSlot_val (mem_range.mp hj).le] at s
    rw [← sum_image (f:=fun i => Occupancy.charge a (a.label w,i)) inj]
    apply sum_subset (subset_univ _)
    intro i _ outside
    have no : ¬i.val < T+1 := fun h => outside
      (mem_image.mpr ⟨i.val,mem_range.mpr h,Fin.ext (atSlot_val h.le)⟩)
    simp [Occupancy.charge,no]
  rw [pot,Q,← rest,mul_sum]
  exact sum_congr rfl (fun t ht => slot_charge a strict _ _ (mem_range.mp ht))

theorem charge_avg (lab : a.label = index D)
    (strict : ∀ x t, (a.step x t).val < T+1 → t < a.step x t) :
    ∑ i, Occupancy.charge a i = avg a D [] := by
  rw [Fintype.sum_prod_type,avg]
  simp only [pot_leaf a strict,lab,Law.scale]
  exact (grid_uniform D (fun i => ∑ t, Occupancy.charge a (i,t))).symm

end
end FlowShop.CurrentPaths.Joint.Survival
#print axioms FlowShop.CurrentPaths.Joint.Survival.charge_avg
