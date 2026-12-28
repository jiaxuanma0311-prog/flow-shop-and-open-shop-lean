import PathPolyBase
import UniformWorkTraversal
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open CheckWork (Small)
open SharpFlow.Tests.Ports.Numbered
open PathWork

def capSteps (b P : ℕ) := 3*PathWork.depth b P+2*blocks b P+3

theorem clock_le (b P : ℕ) (hp : 2 ≤ P) : capSteps b P ≤ (5*coeff b+5)*P := by
  have a := linear b P hp
  unfold seedSize at a
  have e := Nat.div_le_self (PathWork.depth b P) P.log2
  rw [Nat.add_mul,Nat.mul_assoc 5]
  unfold capSteps blocks
  omega

variable (h : CheckOps m) {u x : W → W} (hu : m.poly u)

include h hu
theorem clock_num (b : ℕ) :
    m.poly (fun s => W.nat (capSteps b (u s).list.length)) :=
  m.add (m.add (m.mul (m.const (.nat 3)) (SafeScan.depth_poly hu b))
    (m.mul (m.const (.nat 2)) (SeedProgram.blocks_poly h hu b))) (m.const (.nat 3))

theorem clock_list (hx : m.poly x) (eq : ∀ s, (u s).list.length = Prime.row (x s).list.length+2)
    (b : ℕ) :
    m.poly (fun s => nums (List.range (2^capSteps b (u s).list.length))) := by
  let c := 5*coeff b+5
  have hp (s : W) : 2 ≤ (u s).list.length := by rw [eq];omega
  obtain ⟨v,hv,sz⟩ := check_unary h hu (clock_num h hu b) ((Small.const c).mul Small.par)
    (fun s => (clock_le b _ (hp s)).trans
      (Nat.mul_le_mul_left _ ((u s).len_bound.trans (Nat.le_add_right _ _))))
  have p := check_pow h hv
  simp only [sz] at p
  refine check_range h hx p (Small.par.pow (4*c)) ?_
  intro s
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (clock_le b _ (hp s))
  exact (from_prime (eq s) upper).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (x s).len_bound 2) _)

theorem graph_power :
    m.poly (fun s => W.nat (2^(u s).list.length.log2)) := by
  obtain ⟨v,hv,sz⟩ := check_unary h hu (check_log h hu) Small.par
    (fun s => (Nat.log2_le_self _).trans ((u s).len_bound.trans (Nat.le_add_right _ _)))
  have p := check_pow h hv
  simpa only [sz] using p

theorem row_power (b : ℕ) (hp : ∀ s, 2 ≤ (u s).list.length) :
    m.poly (fun s => W.nat (2^rowsize b (u s).list.length)) := by
  obtain ⟨v,hv,sz⟩ := check_unary h hu (SafeScan.rowsize_poly h hu b)
    ((Small.const (coeff b)).mul Small.par) (fun s => by
      apply Nat.le_trans _ ((linear b _ (hp s)).trans
        (Nat.mul_le_mul_left _ ((u s).len_bound.trans (Nat.le_add_right _ _))))
      unfold seedSize
      exact (Nat.le_mul_of_pos_left _ (show 0 < blocks b (u s).list.length from
        Nat.succ_pos _)).trans (Nat.le_add_left _ _))
  have p := check_pow h hv
  simpa only [sz] using p

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
