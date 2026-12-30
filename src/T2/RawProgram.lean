import T2.Padding
import T2.Tabulate
namespace FinalT2.Export
open SharpFlow SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.PortPoly CheckWork
open FinalT2.Path
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
variable {D : Class} {M : Native D} {H : Provider} {L : ℕ}

theorem universe_cost (ops : CheckOps M) :
    M.poly (fun w => ids (2^Path.depth (prime w))) := by
  apply check_range ops M.identity (positions_cost ops) (Small.par.pow (4*treeFactor))
  intro w
  have h : 2^Path.depth (prime w) ≤ 2^(treeFactor*prime w) := le_rfl
  exact (from_prime rfl h).trans (Nat.pow_le_pow_left (Nat.add_le_add_right w.len_bound _) _)

theorem size_cost (ops : CheckOps M) :
    M.poly (fun w => W.nat (4^(prime w.fst.fst - w.fst.snd.num))) := by
  have h := check_power ops (M.const (.nat 4))
    (slice_drop (M.compose (M.left (M.left M.identity)) (clock ops)) (M.right (M.left M.identity)))
  simp only [W.num,list_seq,List.length_drop,ids,List.length_map,List.length_range] at h
  exact h

/-- The remaining computation before deterministic padding. -/
def RawProgram (M : Native D) (H : Provider) (L : ℕ) : Prop :=
  ∃ f, M.poly f ∧ ∀ x : List Bool, let P := Prime.row x.length + 2
    L ≤ P → ∀ (e : Fin P) (z : Fin (2^seedBits P)),
    f (.pair (.pair (bits x) (.nat e.val)) (.nat z.val)) =
      line (raw P (by omega) (port H) (4^(P-e.val)) z.val)

theorem onePath (ops : CheckOps M) (program : RawProgram M H L) : OnePath M H L := by
  obtain ⟨f,hf,writes⟩ := program
  refine ⟨_,complete_cost (M.compose (M.left (M.left M.identity)) (universe_cost ops)) hf
    (size_cost ops),?_⟩
  intro x P h e z
  have hp : prime (bits x) = P := by rw [prime,bits_length]
  simp only [W.fst,W.snd,W.num,hp,writes x h e z,complete_ok]
  rfl

#print axioms onePath
end FinalT2.Export
