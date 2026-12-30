import JointSlideSum
import JointTerminal
import SeedExistDepth
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset Real
noncomputable section
variable {T b n : ℕ} (c : Config)

def finer (r : ℕ) : Policy T := fun j => group (exponent c j - (r+r))
def slower (r : ℕ) : Policy T := fun j => group (exponent c j + r)
theorem monotone : Monotone (exponent c) := by
  intro i j le
  have h : cap c i ≤ cap c j := by
    rw [cap_power,cap_power]
    exact pow_le_pow_right₀ (by linarith [c.lo]) le
  exact Nat.log_mono_right (Nat.floor_mono h)
theorem fine_nest (r : ℕ) : Nested (T:=T) (finer c r) :=
  fun _ => nest (Nat.sub_le_sub_right (monotone c (Nat.le_succ _)) _)
theorem slow_nest (r : ℕ) : Nested (T:=T) (slower c r) :=
  fun _ => nest (Nat.add_le_add_right (monotone c (Nat.le_succ _)) _)
theorem comparison (r i : ℕ) : Coarsens (slower (T:=T) c r i) (finer c r i) :=
  nest (by omega)
theorem increase (eq : c.β = 1/(2:ℝ)^b) (n t : ℕ) :
    exponent c n + t ≤ exponent c (n+2^b*t) := by
  have base : 1 ≤ cap c n := by
    rw [cap_power]
    exact one_le_pow₀ (by linarith [c.lo])
  have nn : 1 ≤ ⌊cap c n⌋₊ := by exact (Nat.one_le_floor_iff _).mpr base
  have lim : (2:ℝ)^exponent c n ≤ cap c n := by
    have first : (2:ℝ)^exponent c n ≤ (⌊cap c n⌋₊:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊cap c n⌋₊ ≠ 0)
    exact first.trans (Nat.floor_le (positive c n).le)
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.le_floor_iff (positive c _).le,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  rw [cap_power, pow_add, pow_mul,←cap_power]
  exact mul_le_mul lim (pow_le_pow_left₀ (by norm_num) (doubling eq) t)
    (by positivity) (positive _ _).le

theorem ahead (eq : c.β = 1/(2:ℝ)^b) (r i : ℕ) :
    Coarsens (finer (T:=T) c r (i+2^b*(3*r))) (slower c r i) := by
  apply nest
  have h := increase c eq i (3*r)
  omega
end
end FlowShop.CurrentPaths.Joint.Orders
