import GapGameTrackBoundsSplit
import UniformWorkReadData
import UniformWorkCheckDim
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open Closing Closing.Codec Sampling.Flexible.Tagged

/-- Fold over a word using only the indexed, size-bounded recursion rule. -/
theorem reader_ops (h : CheckOps m) : ReaderOps m := by
  constructor
  intro g c a hg size
  let f := fun w b => g (.pair w (.bit b))
  let F := fun s : W => fun i => (((s.list.map W.ok).take i).foldl f c)
  have next := m.key (m.left (m.left m.identity)) (m.right (m.left m.identity)) (m.const .nil)
  have step := m.compose (m.pair (m.right m.identity) (m.neg (m.neg next))) hg
  have run := h.loop (F:=F) (n:=fun s => s.list.length)
    (CheckWork.Small.par.add ((CheckWork.Small.const a).mul CheckWork.Small.par))
    m.identity (m.len m.identity) (m.const c) step (by
      intro s i hi
      change i < s.list.length at hi
      have k : i < (s.list.map W.ok).length := by simpa
      dsimp only [F,W.fst,W.snd,W.num]
      rw [List.take_succ_eq_append_getElem k,List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp only [List.getElem?_eq_getElem hi,Option.getD_some,W.ok,Bool.not_not,List.getElem_map]
      rfl) (by
      intro s i hi
      have e := size ((s.list.map W.ok).take i)
      simp only [List.length_take,List.length_map] at e
      exact Nat.add_le_add (s.len_bound.trans (Nat.le_add_right _ _))
        (e.trans (Nat.mul_le_mul_left _ (by have := s.len_bound; omega))))
  apply (show (fun s => F s s.list.length) =
      (fun s : W => (s.list.map W.ok).foldl f c) from by
    funext s; simp [F, List.take_of_length_le]) ▸ run

/-- Finite preprocessing over the *request*, independently of all advice strings.
Every constant entry is produced by the same parser and finite enumeration. -/
def finiteYes (B : Nat) : List Bits :=
  ((List.range (B+1)).flatMap allBits).filter fun r =>
    ((Codec.parse r).map brute).getD false

private theorem finite_spec (B : Nat) (b : Reader.Parsed) (h : b.requestBits.length ≤ B) :
    b.requestBits ∈ finiteYes B ↔ b.exhaustive.1 = true := by
  have mem : b.requestBits ∈ (List.range (B+1)).flatMap allBits :=
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le h),(allBits_mem _).mpr rfl⟩
  rw [finiteYes,List.mem_filter,and_iff_right mem,b.exhaustive_ok.1]
  have parsed := parse_ok b.view.F b.view.x b.view.v [] b.view.k
  rw [List.append_nil] at parsed
  rw [Reader.Parsed.requestBits,parsed]
  rfl

def finiteLookup (B : Nat) (w : W) := W.bit (decide (w ∈ (finiteYes B).map bits))

theorem finite_poly (m : Native D) (B : Nat) : m.poly (finiteLookup B) := by
  have v := m.mem m.identity (m.const (seq ((finiteYes B).map bits)))
  simp only [list_seq] at v
  exact v

theorem finite_value (B : Nat) (b : Reader.Parsed) (h : b.requestBits.length ≤ B) :
    finiteLookup B (bits b.requestBits) = .bit b.exhaustive.1 := by
  have inj : Function.Injective bits := by
    intro u v eq
    have e := congrArg W.list eq
    simp only [bits,codeList_read] at e
    exact List.map_injective_iff.mpr (@W.bit.inj) e
  unfold finiteLookup
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.mem_map,inj.eq_iff,exists_eq_right,finite_spec B b h]

end SharpFlow.Advice.Eliminate.UniformWork
