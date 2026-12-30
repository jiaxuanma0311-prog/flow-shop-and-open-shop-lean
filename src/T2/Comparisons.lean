import T2.Gaps
namespace FinalT2.Comparisons
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4500
variable {D : Class} {M : Native D} {m n : ℕ} {a : Quote.Dense} {s : Quote.Plan}

/-- A polynomial-time comparison of two jobs on a given machine.
No numerical representation of their start times is requested. -/
def key (w : W) (i j k : ℕ) := W.pair (.pair (.pair w (.nat i)) (.nat j)) (.nat k)
def Output (M : Native D) (s : Quote.Plan) :=
  ∃ cmp, M.poly cmp ∧ ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
    Restricted (Quote.read a) m n →
      (∃ C, RealTimes.Rectangular (Quote.read a) (s a) m n C) ∧
      ∀ i j k, i < m → j < n → k < n →
        ((cmp (key (encDense a) i j k)).ok = true ↔ s a i k < s a i j)

def width (w : W) := (row w 0).list.length

def position (s : Quote.Plan) (a : Quote.Dense) (i j : ℕ) : ℕ :=
  ((Finset.range (width (encDense a))).filter fun k => s a i k < s a i j).card

def compute (cmp : W → W) (w : W) := ArrayPlan.table w.list.length (width w)
  (fun i j => count (row w 0) fun k => (cmp (key w i j k)).ok) (fun _ _ => 1)

theorem poly {cmp : W → W} (hp : M.poly cmp) : M.poly (compute cmp) := by
  have jobs {f : W → W} (hf : M.poly f) := M.tabs
    (row_poly (i:=fun _ => 0) hf (M.const (.nat 0))) 1 0
  have k := M.keep (jobs (M.left (M.left M.identity))) hp
  have h := M.map (M.tabs M.identity 1 0)
    (M.map (jobs (M.left M.identity)) (M.pair (M.len k) (M.const (.nat 1))))
  simp only [list_seq,one_mul,Nat.add_zero,W.fst,List.filter_map,
    List.map_map,Function.comp_def,List.length_map] at h
  exact h

theorem width_eq (shape : Quote.Shape m n a) (pos : 0 < m) : width (encDense a) = n := by
  obtain ⟨r,e,h⟩ := shape.2 0 pos
  rw [width,row_size,e]
  exact h

theorem write (h : Output M s) :
    ∃ g, M.poly g ∧ ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m →
      Restricted (Quote.read a) m n →
      g (encDense a) = ArrayPlan.table m n (position s a) (fun _ _ => 1) := by
  obtain ⟨cmp,hp,good⟩ := h
  refine ⟨_,poly hp,?_⟩
  intro a m n shape lo hi valid
  have w := width_eq shape (by omega)
  have spec := (good a m n shape lo hi valid).2
  rw [compute,w,enc_size,shape.1, ArrayPlan.table, ArrayPlan.table]
  apply congrArg seq
  refine List.map_congr_left fun i hi => ?_
  apply congrArg seq
  refine List.map_congr_left fun j hj => ?_
  have equal : count (row (encDense a) 0) (fun k => (cmp (key (encDense a) i j k)).ok) =
      position s a i j := by
    rw [count_eq,position]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro k hk
    exact (spec i j k (List.mem_range.mp hi) (List.mem_range.mp hj)
      ((Finset.mem_range.mp hk).trans_eq w))
  rw [equal]

theorem strict {i j k : ℕ} (shape : Quote.Shape m n a) (hm : 0 < m) (hj : j < n)
    (early : s a i j < s a i k) : position s a i j < position s a i k := by
  apply Finset.card_lt_card
  constructor
  · intro u hu
    obtain ⟨mem,less⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨mem,less.trans early⟩
  · intro back
    have h := back (show j ∈ (Finset.range (width (encDense a))).filter
      (fun z => s a i z < s a i k) from Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hj.trans_eq (width_eq shape hm).symm),early⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp h).2

#print axioms write
#print axioms strict
end
end FinalT2.Comparisons
