import GapGameClosing
namespace SharpFlow.Advice.Eliminate.Closing
open Sampling.Build

/-- A fixed finite collection of parallel NAND tracks. Each reads
    two tracks at the current position or its two neighbours. -/
inductive Move where
  | left
  | stay
  | right

def Move.index : Move → ℕ → ℕ
  | .left, i => i-1
  | .stay, i => i
  | .right, i => i+1

theorem Move.bound (d : Move) (i : ℕ) : d.index i ≤ i+1 := by
  cases d <;> simp [index]
  omega

inductive Init where
  | input
  | inverse
  | origin
  | split
  | last
  | notOrigin
  | notSplit
  | notLast
  | bit (v : Bool)

def Init.atPos (q n i : ℕ) : Init → Port
  | .input => .key i
  | .inverse => .bit i
  | .origin => .lit (decide (i = 0))
  | .split => .lit (decide (i = q))
  | .last => .lit (decide (i = n))
  | .notOrigin => .lit (!decide (i = 0))
  | .notSplit => .lit (!decide (i = q))
  | .notLast => .lit (!decide (i = n))
  | .bit v => .lit v

def Init.value (q n i : ℕ) (x : Bits) (a : Init) :=
  match a with
  | .inverse => !(atBit x i)
  | _ => read x x (a.atPos q n i)

structure Machine where
  w : ℕ
  boot : Fin w → Init
  fst : Fin w → Move × Fin w
  snd : Fin w → Move × Fin w
  lhs : Fin w
  rhs : Fin w

namespace Machine
variable (M : Machine)
abbrev Line := ℕ → Fin M.w → Port

def initial (q n : ℕ) : M.Line := fun i k => (M.boot k).atPos q n i
def raw : M.Line := fun i k => .bit (k.val + M.w*i)
def view (a : M.Line) (i : ℕ) (p : Move × Fin M.w) : Port := a (p.1.index i) p.2

def layer (a : M.Line) (N : ℕ) : Layer :=
  List.ofFn fun t : Fin (N*M.w) =>
    let i := t.val / M.w
    let k : Fin M.w := ⟨t.val % M.w, Nat.mod_lt _ ((Nat.zero_le _).trans_lt M.lhs.isLt)⟩
    (M.view a i (M.fst k), M.view a i (M.snd k))

theorem step (a : M.Line) (N i : ℕ) (hi : i < N) (input x : Bits) (k : Fin M.w) :
    read input (Program.step input x (M.layer a N)) (M.raw i k) =
      nand (read input x (M.view a i (M.fst k))) (read input x (M.view a i (M.snd k))) := by
  have pos : 0 < M.w := (Nat.zero_le _).trans_lt k.isLt
  have h : k.val + M.w*i < N*M.w := by
    have r := Nat.mul_le_mul_right M.w hi
    rw [Nat.succ_mul,Nat.mul_comm i] at r
    omega
  simp only [raw,read,atBit,Program.step,layer,List.getElem?_map,List.getElem?_ofFn,
    dif_pos h,Option.map_some,Option.getD_some,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt k.isLt,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
  rfl

def stage (q n : ℕ) (x : Bits) : ℕ → ℕ → Fin M.w → Bool
  | 0,i,k => (M.boot k).value q n i x
  | t+1,i,k => nand (stage q n x t ((M.fst k).1.index i) (M.fst k).2)
      (stage q n x t ((M.snd k).1.index i) (M.snd k).2)

def evolve (N : ℕ) (a : M.Line) : ℕ → Net Port → Net Port
  | 0,g => g
  | t+1,g => Program.build id [] (evolve N M.raw t g) (M.layer a N)

theorem evolve_size (N t : ℕ) (a : M.Line) (g : Net Port) :
    (M.evolve N a t g).size = t*(N*M.w)+g.size := by
  induction t generalizing a with
  | zero => simp [evolve]
  | succ t ih =>
    rw [evolve,Program.build_size,ih,layer,List.length_ofFn,Nat.succ_mul]
    omega

/-- The recursive implementation stores N cells, retaining all cells
    which can influence the specified output interval. -/
theorem evolves (q n : ℕ) (x : Bits) (N t : ℕ) (g : Net Port)
    (start : ℕ) (a : M.Line) (y : Bits)
    (ok : ∀ i, i+start < N → ∀ k, read x y (a i k) = M.stage q n x start i k)
    (ht : 0 < t) :
    ∃ out : Bits, (M.evolve N a t g).run (read x y) = g.run (read x out) ∧
      ∀ i, i+(start+t) < N → ∀ k, read x out (M.raw i k) = M.stage q n x (start+t) i k := by
  induction t generalizing start a y with
  | zero => omega
  | succ t ih =>
    rw [evolve, Program.build_eval id [] _ _ x y (read x y) (fun _ => rfl)]
    let z := Program.step x y (M.layer a N)
    have hz (i : ℕ) (hi : i+start+1 < N) (k : Fin M.w) :
        read x z (M.raw i k) = M.stage q n x (start+1) i k := by
      have aux (p : Move × Fin M.w) := ok (p.1.index i) (by have := p.1.bound i; omega) p.2
      unfold z
      rw [M.step a N i (by omega),view,view,aux,aux,stage]
    cases t with
    | zero =>
      refine ⟨z,rfl,?_⟩
      intro i hi k
      exact hz i (by omega) k
    | succ t =>
      obtain ⟨out,h,b⟩ := ih (start+1) M.raw z
        (fun i hi => hz i (by omega)) (by omega)
      refine ⟨out,h,fun i hi k => ?_⟩
      rw [show start+(t+1+1) = start+1+(t+1) by omega]
      exact b i (by omega) k

end Machine
end SharpFlow.Advice.Eliminate.Closing
