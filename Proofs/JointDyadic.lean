import JointAverage
import SeedExistParameters
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Forest Records
noncomputable section
variable {T : ℕ} {Z : Type}

/-- Group slots from 1 through T. The initial instant and infinity are separate. -/
def group (h : ℕ) : Bin T := fun t =>
  if t.val = 0 ∨ t.val = T+1 then t else
  ⟨(t.val-1)/2^h+1, by
    have hd := Nat.div_le_self (t.val-1) (2^h)
    have ht' := t.isLt
    omega⟩

theorem nest {i j : ℕ} (h : i ≤ j) : Coarsens (group (T:=T) j) (group i) := by
  refine ⟨group (j-i),?_⟩
  funext t
  apply Fin.ext
  by_cases e : t.val = 0 ∨ t.val = T+1
  · simp only [Function.comp_apply,group,if_pos e]
  have ht : (group i t).val ≠ 0 ∧ (group i t).val ≠ T+1 := by
    have hd := Nat.div_le_self (t.val-1) (2^i)
    have ht' := t.isLt
    simp only [group,if_neg e]
    refine ⟨Nat.succ_ne_zero _,?_⟩
    intro he
    have a : T ≤ t.val - 1 := le_trans (Nat.succ.inj he).symm.le hd
    omega
  rw [Function.comp_apply]
  conv_rhs =>
    arg 1
    unfold group
    simp only [if_neg e]
  simp only [group,if_neg e] at ht
  simp only [if_neg (not_or.mpr ht)]
  simp only [group,if_neg e,Nat.add_sub_cancel,Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le h]

def exponent (c : Config) (j : ℕ) := Nat.log 2 ⌊cap c j⌋₊
theorem drop (c : Config) (j : ℕ) : exponent c (j+1) ≤ exponent c j + 1 := by
  have p := positive c j
  have r := positive c (j+1)
  have h := (Nat.floor_lt (le_of_lt p)).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊cap c j⌋₊)
  push_cast at h
  rw [Nat.succ_eq_add_one] at h
  have s : ⌊cap c (j+1)⌋₊ < 2^(exponent c j+1+1) := by
    rw [Nat.floor_lt r.le,Nat.cast_pow,Nat.cast_ofNat,pow_succ,cap]
    unfold exponent
    linarith [mul_le_mul_of_nonneg_right c.hi p.le]
  by_cases e : ⌊cap c (j+1)⌋₊ = 0
  · simp [exponent,e]
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow e s)

def remaining (j : ℕ) (w : Word) := j - w.count false
def scale (a : Sample Z T) (d : ℕ) : Bins T :=
  fun w => group (exponent a.cfg (remaining a.j w) - d)

theorem next (a : Sample Z T) (d : ℕ) (w : Word) (i : Bool) :
    Coarsens (scale a d (i::w)) (scale a (d+1) w) := by
  apply nest
  cases i with
  | true => simp [remaining]; omega
  | false =>
    simp only [remaining,List.count_cons_self]
    have p := drop a.cfg (a.j - (w.count false + 1))
    by_cases e : w.count false < a.j
    · rw [show a.j-w.count false = a.j-(w.count false + 1)+1 by omega]
      omega
    · rw [show a.j-w.count false = 0 by omega,show a.j-(w.count false + 1) = 0 by omega]
      omega

theorem schedule (a : Sample Z T) (small : a.cfg.β ≤ 1/4) (d n i : ℕ) (hi : i < n) :
    Y a small (scale a (d+i)) ≤
    (2+6*a.cfg.η*a.d+3*C a small (scale a (d+n)))+
    (1-a.cfg.β/4)*Y a small (scale a (d+(i+1))) := by
  rw [← Nat.add_assoc]
  exact avg_recur a small _ _ _ (next a (d+i)) (fun _ => nest (Nat.sub_le_sub_left (by omega) _))

end
end FlowShop.CurrentPaths.Joint.Endpoints
