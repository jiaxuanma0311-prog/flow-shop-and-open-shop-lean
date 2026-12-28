import JointMeasuredQuery
import CheckWorkEmit
namespace SharpFlow.Advice.Eliminate.Wiring
open CheckWork FlowShop.CurrentPaths Seed Seed.Existence SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 3600
set_option exponentiation.threshold 6000

def tile (i : ℕ) (x : Bits) (r : Fin (R i)) (k : Fin (W i)) : PathWork.Symbol :=
  let a := CheckWork.raw i x r k
  let s := expand i (if a < A i then a else 0)
  (s.1,s.2.toArray)

def toRows (i : ℕ) (x : Bits) :=
  PathWork.build fun r => PathWork.build fun k => tile i x r k

theorem materialize (i : ℕ) (x : Bits) :
    toRows i x = PathWork.emitRows (Wiring.ordered i x) := by
  unfold toRows PathWork.emitRows
  apply congrArg PathWork.build
  funext r
  apply congrArg PathWork.build
  funext k
  have diff : CheckWork.raw i x r k = total (A i) (fun j => input x (addr (A i) (pair r k) j) * j) := by
    rw [CheckWork.raw,fetch,Code.eval,dimA]
    apply congrArg (total (A i))
    funext a
    change input x (addr (dA.val i) (addr (W i) r k) a) * a = _
    rw [dimA]
    rfl
  have index : (if CheckWork.raw i x r k < A i then CheckWork.raw i x r k else 0) =
      (digit i x (pair r k)).val := by
    rw [diff]
    unfold digit
    dsimp only
    split <;> simp [*]
  unfold tile
  dsimp only
  rw [index,expand_eq]
  rfl

def rawInput (H : Provider) (i : ℕ) (x : Bits) : PathWork.Input :=
  ⟨toRows i x,PathWork.build (fun k : Fin (PathWork.blocks 26 (i+2)) =>
    PathWork.portsArray _ (SharpFlow.Tests.Ports.Numbered.read (d:=2^13)
      (SharpFlow.Tests.Ports.Numbered.compile H (PathWork.graphSize 26 (i+2) k.val) (2^13)).1))⟩

def rawListing (H : Provider) (i : ℕ) (x : Bits) :=
  PathWork.flatten (PathWork.enumerate (rawInput H i x) 26 (i+2)).1

theorem raw_eq_list (H : Provider) (i : ℕ) (x : Bits) :
    rawListing H i x = listing H i x := by
  rw [rawListing,rawInput,materialize]
  rfl

theorem unpack_small :
    CheckWork.Small (fun q => CheckWork.emitFee (Prime.Search.rowIndex q)) :=
  subst_small emit_small row_small

end SharpFlow.Advice.Eliminate.Wiring
