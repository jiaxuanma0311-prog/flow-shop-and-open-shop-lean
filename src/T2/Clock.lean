import T2.ExportPaths
import UniformWorkSafeCore
import PortPolyGrid
namespace FinalT2.Export
open SharpFlow SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.PortPoly CheckWork
open FinalT2.Path
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
set_option exponentiation.threshold 500
variable {D : Class} {M : Native D}
def prime (w : W) := Prime.row w.list.length + 2

theorem clock (ops : CheckOps M) :
    M.poly (fun w => ids (prime w)) := by
  obtain ⟨v,hv,eq⟩ := SafeScan.row_count ops M.identity
  simpa only [ids,prime,eq,one_mul] using M.tabs hv 1 2

theorem pred_cost (ops : CheckOps M) {u : W → W} (hu : M.poly u) :
    M.poly (fun w => W.nat ((u w).list.length-1).log2) := by
  have pred := check_log ops (slice_drop hu (M.const (.nat 1)))
  simp only [list_seq,List.length_drop,W.num] at pred
  exact pred

theorem g_cost (ops : CheckOps M) {u : W → W} (hu : M.poly u) :
    M.poly (fun w => W.nat (g (u w).list.length)) :=
  M.div (check_log ops hu) (M.const (.nat Path.denominator))

theorem depth_cost {u : W → W} (hu : M.poly u) :
    M.poly (fun w => W.nat (Path.depth (u w).list.length)) :=
  M.mul (M.const (.nat treeFactor)) (M.len hu)

theorem walk_cost (ops : CheckOps M) {u : W → W} (hu : M.poly u) :
    M.poly (fun w => W.nat (Path.walk (u w).list.length)) :=
  M.mul (M.const (.nat 60)) (M.add (pred_cost ops hu) (M.const (.nat 1)))

theorem fresh_cost (ops : CheckOps M) {u : W → W} (hu : M.poly u) :
    M.poly (fun w => W.nat (freshBits (u w).list.length)) :=
  M.add (M.mul (M.const (.nat 25)) (g_cost ops hu))
    (M.mul (M.mul (M.const (.nat 13)) (walk_cost ops hu)) (M.const (.nat cols)))

theorem blocks_cost (ops : CheckOps M) {u : W → W} (hu : M.poly u) :
    M.poly (fun w => W.nat (blocks (u w).list.length)) :=
  M.add (M.div (depth_cost hu) (g_cost ops hu)) (M.const (.nat 1))

theorem join_cost {f v q r : W → ℕ}
    (hf : M.poly fun w => W.nat (f w)) (hv : M.poly fun w => W.nat (v w))
    (hq : M.poly fun w => W.nat (q w)) (hr : M.poly fun w => W.nat (r w)) :
    M.poly (fun w => W.nat (f w + 2 * v w + q w * r w)) :=
  M.add (M.add hf (M.mul (M.const (.nat 2)) hv)) (M.mul hq hr)

theorem exponent_cost (ops : CheckOps M) {u : W → W} (hu : M.poly u) :
    M.poly (fun w => W.nat (seedBits (u w).list.length)) :=
  join_cost (check_log ops hu) (depth_cost hu) (blocks_cost ops hu) (fresh_cost ops hu)

def enumerated (q : ℕ) := 2^min (seedBits q) (seedConstant*q)

theorem enum_cost (ops : CheckOps M) :
    M.poly (fun w => ids (enumerated (prime w))) := by
  have t := clock ops
  have k := exponent_cost ops t
  have len := slice_take (M.tabs t seedConstant 0) k
  have n := check_pow ops len
  simp only [ids,list_seq,List.length_map,List.length_range,Nat.add_zero,List.length_take,W.num] at n
  refine check_range ops M.identity n (Small.par.pow (4*seedConstant)) ?_
  intro w
  have b : enumerated (prime w) ≤ 2^(seedConstant*prime w) :=
    Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  exact (from_prime rfl b).trans (Nat.pow_le_pow_left (Nat.add_le_add_right w.len_bound _) _)

theorem enum_exact {P : ℕ} (large : Large P) : enumerated P = 2^seedBits P := by
  rw [enumerated,seedConstant,min_eq_left (seed_length P large)]

theorem positions_cost (ops : CheckOps M) :
    M.poly (fun w => W.nat (2^Path.depth (prime w))) := by
  have t := check_pow ops (M.tabs (clock ops) treeFactor 0)
  simp only [ids,list_seq,List.length_map,List.length_range,Nat.add_zero] at t
  exact t

#print axioms clock
#print axioms enum_cost
#print axioms positions_cost
end FinalT2.Export
