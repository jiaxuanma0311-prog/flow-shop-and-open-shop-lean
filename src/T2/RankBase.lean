import TailParamsExplicit
namespace FinalT2.Rank
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting Wiring.Threshold Wiring.Threshold.ArrayPlan
set_option maxHeartbeats 720000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 7100

variable {D : Class} {M : Native D}


def RankProgram (M : Native D) (rank : Quote.Dense → Grid) : Prop :=
  ∃ g, M.poly g ∧ ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
    Restricted (Quote.read a) m n →
    g (encDense a) = ArrayPlan.table m n (rank a) (fun _ _ => 1)

def intTable (m n : ℕ) (r : Grid) := ArrayPlan.table m n r (fun _ _ => 1)
def decode (w : W) : Grid := fun i j => (ArrayPlan.get w i j).fst.num

theorem read_int {m n i j : ℕ} (r : Grid) (hi : i < m) (hj : j < n) :
    decode (intTable m n r) i j = r i j := by
  rw [decode,intTable,table_get _ _ hi hj]
  rfl

theorem tabulate {u : W → W} {f : W → ℕ → W} (hu : M.poly u)
    (hf : M.poly (fun w => f w.fst w.snd.num)) :
    M.poly (fun w => seq ((List.range (u w).list.length).map (f w))) := by
  have h := M.map (M.tabs hu 1 0) hf
  simp only [one_mul,Nat.add_zero,list_seq,List.map_map,Function.comp_def,W.fst,W.snd,W.num] at h
  exact h

theorem intTable_poly {r : W → Grid} {m n : W → W}
    (hm : M.poly m) (hn : M.poly n)
    (hr : M.poly (fun w => W.nat (r w.fst.fst w.fst.snd.num w.snd.num))) :
    M.poly (fun w => intTable (m w).list.length (n w).list.length (r w)) := by
  have p := M.pair hr (M.const (.nat 1))
  apply tabulate (f:=fun w i => seq ((List.range (n w).list.length).map
    (fun j => W.pair (.nat (r w i j)) (.nat 1)))) hm
  exact tabulate (f:=fun w j => W.pair (.nat (r w.fst w.snd.num j)) (.nat 1))
    (M.compose (M.left M.identity) hn) p

theorem shape {a : Quote.Dense} {m n : ℕ} (h : Quote.Shape m n a) (hm : 0 < m) :
    (encDense a).list.length = m ∧ (row (encDense a) 0).list.length = n := by
  obtain ⟨v,e,w⟩ := h.2 _ hm
  exact ⟨(enc_size a).trans h.1,by rw [row_size,e];exact w⟩

#print axioms intTable_poly
end FinalT2.Rank
