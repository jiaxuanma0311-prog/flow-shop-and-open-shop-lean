import TailParamsMain

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop Closing SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D : Class} {M : Native D}

namespace ArrayPlan

/-- The schedule tape is a row-major list of lists of pairs of naturals. -/
def get (x : W) (i j : ℕ) := row (row x i) j

def val (w : W) : ℝ := (w.fst.num : ℝ) / w.snd.num

/-- The input tape here consists of the matrix and the start-time array. -/
def finish (x : W) (i j : ℕ) : W :=
  let t := get x.snd i j
  .pair (.nat (t.fst.num + cell x.fst i j * t.snd.num)) (.nat t.snd.num)

def entries (x : W) : W :=
  seq ((List.range x.fst.list.length).flatMap fun i =>
    (List.range (row x.fst i).list.length).map (finish x i))

theorem entries_poly (M : Native D) : M.poly entries := by
  have input := M.left (M.left M.identity)
  have times := M.right (M.left (M.left M.identity))
  have i := M.right (M.left M.identity)
  have j := M.right M.identity
  have dur := M.key (M.key (M.left (M.left (M.left M.identity))) i (M.const .nil)) j (M.const .nil)
  have atTime := M.key (M.key times i (M.const .nil)) j (M.const .nil)
  have term := M.pair (M.add (M.left atTime) (M.mul dur (M.right atTime)))
    (M.add (M.right atTime) (M.const (.nat 0)))
  have perRow := M.map (M.tabs (M.key input (M.right M.identity) (M.const .nil)) 1 0) term
  have all := M.flatten (M.map (M.tabs (M.left M.identity) 1 0) perRow)
  simp only [one_mul,Nat.add_zero,list_seq,List.map_map,List.flatMap_map,
    Function.comp_def,W.fst,W.snd,W.num] at all
  exact all

variable {a : Quote.Dense} {m n : ℕ} {x : W}

theorem membership (shape : Quote.Shape m n a) (z : W) :
    z ∈ (entries (.pair (encDense a) x)).list ↔
    ∃ i j, i < m ∧ j < n ∧ finish (.pair (encDense a) x) i j = z := by
  simp only [entries,list_seq,List.mem_flatMap,List.mem_range,List.mem_map,W.fst,enc_size,shape.1]
  have len (i : ℕ) (hi : i < m) : (row (encDense a) i).list.length = n := by
    obtain ⟨r,e,h⟩ := shape.2 i hi
    rw [row_size,e]
    exact h
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    exact ⟨i,j,hi,by rwa [len i hi] at hj,h⟩
  · rintro ⟨i,j,hi,hj,h⟩
    exact ⟨i,hi,j,by rwa [len i hi],h⟩

theorem finish_val {i j : ℕ} (pos : 0 < (get x i j).snd.num) :
    val (finish (.pair (encDense a) x) i j) = val (get x i j) + Quote.read a i j := by
  simp only [val,finish,W.fst,W.snd,W.num,at_cell,Nat.cast_add,Nat.cast_mul]
  rw [add_div,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr pos.ne')]

end ArrayPlan
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
