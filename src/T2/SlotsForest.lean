import T2.SlotsPinsker
import JointShiftSize
namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Forest Endpoints
variable {D : ℕ}

/-- Sum a local quantity at each active vertex, with the probability of
the corresponding prefix under a uniformly random position. -/
abbrev Fee := ℕ → ℕ → Word → ℝ

def sub (g : Fee) : ℕ → ℕ → Word → ℝ
  | 0,_,_ => 0
  | _+1,0,_ => 0
  | d+1,j+1,w => (sub g d j (w++[false]) + sub g d (j+1) (w++[true]))/2 +
      g d (j+1) w

def forest (g : Fee) (j : ℕ) : ℕ → ℕ → Word → ℝ
  | d,0,w => sub g d j w
  | 0,_+1,_ => 0
  | d+1,k+1,w =>
     (forest g j d k (w++[false]) + forest g j d (k+1) (w++[true]))/2

theorem sub_linear {f g h : Fee} (a b : ℝ)
    (le : ∀ d j w, f d j w ≤ a*g d j w + b*h d j w) (d j : ℕ) (w : Word) :
    sub f d j w ≤ a*sub g d j w + b*sub h d j w := by
  induction d generalizing j w with
  | zero => simp [sub]
  | succ d ih =>
    cases j with
    | zero => simp [sub]
    | succ j =>
      rw [sub,sub,sub]
      linarith only [ih j (w++[false]),ih (j+1) (w++[true]),le d (j+1) w]

theorem forest_linear {f g h : Fee} (a b : ℝ)
    (le : ∀ d j w, f d j w ≤ a*g d j w + b*h d j w) (j d k : ℕ) (w : Word) :
    forest f j d k w ≤ a*forest g j d k w + b*forest h j d k w := by
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact sub_linear a b le _ _ _
    | succ k => simp [forest]
  | succ d ih =>
    cases k with
    | zero => exact sub_linear a b le _ _ _
    | succ k =>
      rw [forest,forest,forest]
      linarith only [ih k (w++[false]),ih (k+1) (w++[true])]

theorem forest_mono {f g : Fee} (a : ℝ)
    (le : ∀ d j w, f d j w ≤ a*g d j w) (j d k : ℕ) (w : Word) :
    forest f j d k w ≤ a*forest g j d k w := by
  simpa using forest_linear (f:=f) (g:=g) (h:=g) a 0 (by simpa) j d k w

variable (p : Weights (2^D) T) (ζ : ℝ)

/-- Grouped read masses Z, with the probability of the position prefix
and the normalisation of F both undone. -/
def readAt (d : ℕ) (w : Word) (h : Bin T) (i : Clock T) :=
  ζ*((2:ℝ)^D/(2:ℝ)^d)*grid (index D) d w (block univ h i) p

theorem read_nn (nn : ∀ z, 0 ≤ p z) (zp : 0 ≤ ζ) (d : ℕ) (w : Word)
    (h : Bin T) (i : Clock T) : 0 ≤ readAt p ζ d w h i :=
  mul_nonneg (by positivity) (grid_nn _ _ _ _ nn)

theorem read_avg (d : ℕ) (w : Word) (h : Bin T) (i : Clock T) :
    readAt p ζ (d+1) w h i =
      (readAt p ζ d (w++[false]) h i + readAt p ζ d (w++[true]) h i)/2 := by
  unfold readAt
  rw [grid_split,pow_succ]
  ring

def binFee (H : Policy T) (f : ℝ → ℝ → ℝ) : Fee := fun d j w =>
  ∑ i, f (readAt p ζ d (w++[false]) (H j) i) (readAt p ζ d (w++[true]) (H j) i)

def info (H : Policy T) : Fee := fun d j w => binFee p ζ H fork d j w / 2

theorem step (H : Policy T) (d j : ℕ) (w : Word) :
    info p ζ H d j w =
      ζ*((2:ℝ)^D/2^(d+1)) * one (index D) d w (H j) univ p := by
  simp only [info,binFee,readAt,fork_scale,← mul_sum,one,pow_succ]
  ring

theorem sub_cost (H : Policy T) (d j : ℕ) (w : Word) :
    sub (info p ζ H) d j w = ζ*((2:ℝ)^D/2^d)*cost (index D) H d j w univ p := by
  induction d generalizing j w with
  | zero => simp [sub,cost]
  | succ d ih =>
    cases j with
    | zero => simp [sub,cost]
    | succ j =>
      rw [sub,cost,ih,ih,step,pow_succ]
      ring

theorem forest_cost (H : Policy T) (j d k : ℕ) (w : Word) :
    forest (info p ζ H) j d k w = ζ*((2:ℝ)^D/2^d)*sumCost (index D) H j d k w p := by
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact sub_cost p ζ H _ _ _
    | succ k => simp [forest,sumCost]
  | succ d ih =>
    cases k with
    | zero => exact sub_cost p ζ H _ _ _
    | succ k =>
      rw [forest,sumCost,ih,ih,pow_succ]
      ring

def Y (H : Policy T) (j k : ℕ) :=
  forest (binFee p ζ H χ) j D k []

theorem information (nn : ∀ z, 0 ≤ p z) (zp : 0 < ζ) {H : Policy T} {j k : ℕ}
    (o : Order 1 H j k D) :
    Y p ζ H j k / ζ ≤ 4*Reveal.charge p o.tree ∧
    Reveal.charge p o.tree ≤ Y p ζ H j k / (2*ζ) := by
  have bound (d j w) :
      binFee p ζ H χ d j w ≤ 4*info p ζ H d j w ∧
      info p ζ H d j w ≤ (1/2)*binFee p ζ H χ d j w := by
    have a := sum_le_sum (s:=univ) fun i _ => binary_pinsker
      (read_nn p ζ nn zp.le d (w++[false]) (H j) i)
      (read_nn p ζ nn zp.le d (w++[true]) (H j) i)
    have b := sum_le_sum (s:=univ) fun i _ => fork_high
      (read_nn p ζ nn zp.le d (w++[false]) (H j) i)
      (read_nn p ζ nn zp.le d (w++[true]) (H j) i)
    rw [←mul_sum] at a
    unfold info binFee
    constructor <;> linarith
  have low := forest_mono 4 (fun d j w => (bound d j w).1) j D k []
  have high := forest_mono (1/2) (fun d j w => (bound d j w).2) j D k []
  rw [forest_cost,div_self (by positivity),mul_one] at low high
  rw [o.formula,div_le_iff₀ zp,le_div_iff₀ (by positivity)]
  unfold Y
  constructor <;> linarith

#print axioms information

end
end FinalT2.Path.Slots

