import T2.LinearInstance
namespace FinalT2.Linear
open FlowShop.Game FlowShop.Game.Projection Projection.LocalWires
open SharpFlow.Advice SharpFlow.Advice.Eliminate
set_option maxHeartbeats 650000
variable {n D i j P : ℕ}

def widthFactor (n : ℕ) := 1+2*n
def vectorFactor (n : ℕ) := 2*widthFactor n+(widthFactor n)^2
def seedFactor (n : ℕ) := 1+widthFactor n+vectorFactor n

theorem dimension_bounds (n : ℕ) (hd : 1 ≤ D) (hi : i ≤ D^2) (hj : j ≤ D) :
    1 + n*(j+D*i) ≤ widthFactor n*D^3 ∧
    2*(1+n*i) + (1+n*i)*(1+n*D*(j+D*i)) ≤ vectorFactor n*D^6 := by
  have h2 : 1 ≤ D^2 := one_le_pow₀ hd
  have h3 : 1 ≤ D^3 := one_le_pow₀ hd
  have h4 : 1 ≤ D^4 := one_le_pow₀ hd
  have w : j+D*i ≤ 2*D^3 := by
    have a : j ≤ D^3 := hj.trans (Nat.le_self_pow (by decide) _)
    have b : D*i ≤ D^3 := (Nat.mul_le_mul_left D hi).trans_eq (by ring)
    omega
  have r : 1+n*i ≤ widthFactor n*D^2 :=
    (Nat.add_le_add h2 (Nat.mul_le_mul (show n ≤ 2*n by omega) hi)).trans_eq
      (by unfold widthFactor; ring)
  have t : 1+n*D*(j+D*i) ≤ widthFactor n*D^4 :=
    (Nat.add_le_add h4 (Nat.mul_le_mul_left (n*D) w)).trans_eq (by unfold widthFactor; ring)
  refine ⟨(Nat.add_le_add h3 (Nat.mul_le_mul_left n w)).trans_eq (by unfold widthFactor;ring),?_⟩
  have rr := r.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide : 2 ≤ 6)))
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 rr) (Nat.mul_le_mul r t)).trans_eq
    (by unfold vectorFactor; ring)

theorem small_grid {I J : Type} [Fintype I] [Fintype J] (n : ℕ)
    (hd : 1 ≤ D) (hi : Fintype.card I ≤ D^2) (hj : Fintype.card J ≤ D) (hp : D^16 ≤ P) :
    P^(1+Fintype.card (Readout n D I J)+Fintype.card (Variables n D I J)) ≤
      2^((8+(seedFactor n)^2)*P) := by
  obtain ⟨h1,h2⟩ := dimension_bounds n hd hi hj
  obtain ⟨readout,vars⟩ := dimensions (I:=I) (J:=J) n D
  rw [readout,vars]
  have h : D^12 ≤ P := (Nat.pow_le_pow_right hd (by decide)).trans hp
  apply bounded_power ((one_le_pow₀ hd).trans h)
  have add := Nat.add_le_add (Nat.add_le_add (one_le_pow₀ hd : 1 ≤ D^6)
    (h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide : 3 ≤ 6))))) h2
  refine (Nat.pow_le_pow_left add 2).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left ((seedFactor n)^2) h)
  exact le_of_eq (by unfold seedFactor;ring)

#print axioms small_grid
end FinalT2.Linear
