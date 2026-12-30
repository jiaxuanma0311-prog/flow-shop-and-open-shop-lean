import JointProfilesMass
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j m : ℕ} {w : Word} {a : Sample (Fin (2^D)) T}
    {e : Law (Clock T)} {W : Weight T}

/-- slot t is occupied when the read has entered before t and has
not left before t. Slot zero is never occupied. -/
def beforeSlot (t : ℕ) : TestTick T := fun z =>
  if t = 0 then 0 else occ (t-1) z

theorem before_unit (t : ℕ) : unitTest (beforeSlot (T:=T) t) := by
  intro i
  unfold beforeSlot occ cover
  split_ifs <;> norm_num

theorem indicator_unit (i : Clock T) : unitTest (T:=T) (fun z => ind id i z.b) := by
  intro z
  change 0 ≤ ind id i z.b ∧ ind id i z.b ≤ 1
  unfold ind
  split <;> norm_num

@[simp] theorem before_zero : beforeSlot (T:=T) 0 = fun _ => 0 := by
  funext z
  simp [beforeSlot]

theorem before_nz {t : ℕ} (h : t ≠ 0) :
    beforeSlot (T:=T) t = occ (t-1) := by
  funext z
  simp [beforeSlot,h]

@[simp] theorem X_zero (a : Sample (Fin (2^D)) T) (d : ℕ) (w : Word) :
    X a d w 0 = 0 := by simp [X]

theorem Inside.X_slot (h : Inside a d j w m e W) (t : ℕ) :
    X a d w t = a.S * part a d w (beforeSlot t) := by
  by_cases z : t = 0
  · subst t
    rw [X_zero,h _ (before_unit 0)]
    simp only [before_zero,vzero,mul_zero]
  simp only [X,before_nz z,if_neg z]

theorem Inside.X_range (h : Inside a d j w m e W) (hw : GoodWeight W) (t : ℕ)
    (_ht : t ≤ T+1) : 0 ≤ X a d w t ∧ X a d w t ≤ a.S := by
  rw [h.X_slot]
  exact ⟨mul_nonneg a.sp.le (h.mass_nn hw (before_unit t)),
    mul_le_of_le_one_right a.sp.le (h.mass_le hw (before_unit t))⟩

theorem Inside.Z_nn (h : Inside a d j w m e W) (hw : GoodWeight W) (i : Clock T) :
    0 ≤ Z a d w i := h.mass_nn hw (indicator_unit i)

theorem Inside.Z_le_X (h : Inside a d j w m e W) (hw : GoodWeight W)
    (strict : ∀ x u, (a.step x u).val < T+1 → u < a.step x u)
    (t : ℕ) (ht : t ≤ T) :
    a.S * Z a d w (atSlot T t) ≤ X a d w t := by
  rw [Z,h.X_slot,h _ (indicator_unit _),h _ (before_unit _),value,value]
  apply mul_le_mul_of_nonneg_left _ a.sp.le
  apply div_le_div_of_nonneg_right _ (positive _ _).le
  apply weigh_mono hw
  intro u k
  let r := (walk a d j w m u).read k
  apply Occupancy.sum_compare r.book
  intro z hz
  change ind id (atSlot T t) z.b ≤ beforeSlot t z
  by_cases b : z.b = atSlot T t
  · have slot : z.b.val = t := by rw [b,atSlot_val (by omega)]
    have eq := ((walk_valid a d j w m u k).tick z hz).2.1
    have inc : z.a.val < t := by
      have below : (a.step z.x z.a).val < T+1 := by rw [←eq,slot];omega
      have back : z.a < z.b := by rw [eq];exact strict _ _ below
      exact lt_of_lt_of_eq (show z.a.val < z.b.val from back) slot
    have active : z.a.val ≤ t-1 ∧ t-1 < z.b.val := by omega
    simp only [ind,id_eq,if_pos b,beforeSlot,if_neg (by omega : t ≠ 0),occ,cover,
      if_pos active,le_refl]
  simp only [ind,id_eq,if_neg b]
  exact (before_unit t z).1

def passed (t : ℕ) (u : Clock T) : ℝ := if u.val < t then 1 else 0

theorem before_count {step : Word → Clock T → Clock T} {r : Trace Word T} {i : Clock T}
    (ok : Valid step i r) (t : ℕ) :
    r.count (beforeSlot t) = passed t i - passed t r.out := by
  cases t with
  | zero => simp [count,before_zero,passed]
  | succ t =>
    have le : i.val ≤ r.out.val := ok.later
    simp only [before_nz (Nat.succ_ne_zero t),Nat.add_sub_cancel,ok.occupancy]
    unfold passed cover
    split_ifs <;> first | norm_num1; done | omega

theorem passed_step (u : Clock T) (t : ℕ) (ht : t ≤ T) :
    passed (t+1) u - passed t u = ind id (atSlot T t) u := by
  have eq : u = atSlot T t ↔ u.val = t := by rw [Fin.ext_iff,atSlot_val (by omega)]
  simp only [passed,ind,id_eq,eq]
  split_ifs <;> first | norm_num1; done | omega

theorem weigh_diff (e : Law (Clock T)) (p : Clock T → Law (Trace Word T)) (W f g : Weight T) :
    weigh e p W f - weigh e p W g = weigh e p W (fun i r => f i r - g i r) := by
  simp only [weigh,mul_sub,Law.minus]

theorem Inside.X_delta (h : Inside a d j w m e W) (t : ℕ) (ht : t ≤ T) :
    X a d w (t+1) - X a d w t =
      a.S / Forest.cap a.cfg j * weigh e (walk a d j w m) W
        (fun i r => ind id (atSlot T t) i - ind id (atSlot T t) r.out) := by
  rw [h.X_slot,h.X_slot,h _ (before_unit _),h _ (before_unit _),value,value,
    ←mul_sub,←sub_div,weigh_diff,mul_div_assoc',div_mul_eq_mul_div]
  congr 2
  apply weigh_eq
  intro i k
  have ok := walk_valid a d j w m i k
  rw [before_count ok,before_count ok,←passed_step _ _ ht,←passed_step _ _ ht]
  ring
end
end FlowShop.CurrentPaths.Joint.Survival
