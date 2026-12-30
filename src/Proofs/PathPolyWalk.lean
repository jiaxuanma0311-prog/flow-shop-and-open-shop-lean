import PathPolyLayer
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open PathWork CheckWork

def key (w : W) (j : ℕ) (d : W) := w.list[j]?.getD d

theorem key_bound (w : W) (i : ℕ) (d : W) : (key w i d).mass ≤ max w.mass d.mass := by
  rw [key]
  cases h : w.list[i]? with
  | none => exact le_max_right _ _
  | some y =>
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact (w.member _ (List.getElem_mem hi)).trans (le_max_left _ _)

theorem array_key {α : Type} (f : α → W) (a : Array α) (i : ℕ) (d : α) :
    key (seq (a.toList.map f)) i (f d) = f (a[i]?.getD d) := by
  simp only [key,list_seq,List.getElem?_map,Array.getElem?_toList]
  cases a[i]? <;> rfl

def rel (w : W) (i : ℕ) := key w i W.nil

theorem matrix_key (a : Array (Array ℕ)) (j : ℕ) :
    rel (matrix a) j = vector (a[j]?.getD #[]) := array_key vector a _ #[]
theorem cube_key (a : Array (Array (Array ℕ))) (j : ℕ) :
    rel (cube a) j = matrix (a[j]?.getD #[]) := array_key matrix a _ #[]
theorem vector_key (a : Array ℕ) (j r : ℕ) :
    key (vector a) j (.nat r) = W.nat (a[j]?.getD r) := array_key W.nat a _ r
theorem symbol_at (a : PathWork.Input) (r j : ℕ) :
    key (rel (rows a.advice) r) j (symbol ((true,true),#[])) =
      symbol (a.get r j) := by
  have h : rel (rows a.advice) r = row (a.advice[r]?.getD #[]) :=
    array_key row a.advice r #[]
  rw [h]
  exact array_key symbol _ _ _

def move (s : W) (k x : ℕ) :=
  let z := (key s.snd.fst k (.nat 0)).num
  (key (rel s.fst z) x (.nat x)).num

def trajectory (s : W) : ℕ → ℕ
  | 0 => s.snd.snd.fst.num
  | k+1 => move s k (trajectory s k)

def foldWalk (s : W) := W.nat (trajectory s s.snd.snd.snd.list.length)

theorem move_bound (s : W) (k x : ℕ) : (move s k x).log2 ≤ max s.mass x.log2 := by
  let r := rel s.fst (key s.snd.fst k (.nat 0)).num
  have hr : r.mass ≤ max s.fst.mass 1 := key_bound _ _ _
  have a := s.fst_bound
  change (key r x (.nat x)).num.log2 ≤ _
  cases h : r.list[x]? with
  | none => simp [key,h,W.num]
  | some y =>
    have h' : key r x (.nat x) = y := by simp [key,h]
    rw [h']
    obtain ⟨p,rfl⟩ := List.getElem?_eq_some_iff.mp h
    have ty := (r.member _ (List.getElem_mem p))
    have := (r.list[x]'p).numeric
    have one : 1 ≤ s.mass := by cases s <;> simp [W.mass]
    omega

theorem trajectory_bound (s : W) (i : ℕ) : (trajectory s i).log2 ≤ s.mass := by
  induction i with
  | zero => exact s.snd.snd.fst.numeric.trans (s.snd.snd.fst_bound.trans (s.snd.snd_bound.trans s.snd_bound))
  | succ i ih => exact (move_bound _ _ _).trans (max_le le_rfl ih)

theorem poly_walk (ops : CheckOps m) : m.poly foldWalk := by
  have src := m.left (m.left m.identity)
  have k := m.right (m.left m.identity)
  have x := m.right m.identity
  have z := m.key (m.left (m.right src)) k (m.const (.nat 0))
  have r := m.key (m.left src) z (m.const .nil)
  have core := m.add (m.key r x x) (m.const (.nat 0))
  have base := m.add (m.left (m.right (m.right m.identity))) (m.const (.nat 0))
  have l := m.len (m.right (m.right (m.right m.identity)))
  refine ops.loop (n:=fun s => s.snd.snd.snd.list.length)
    (F:=fun s k => .nat (trajectory s k)) (Small.par.add Small.par)
    m.identity l ?_ core ?_ ?_
  · simpa only [W.num,Nat.add_zero,trajectory] using base
  · intro s i _
    simp only [W.fst,W.snd,W.num,Nat.add_zero,trajectory,move,rel,key]
  · intro s i _
    have z := s.snd.snd.snd.len_bound.trans
      (s.snd.snd.snd_bound.trans (s.snd.snd_bound.trans s.snd_bound))
    have y := trajectory_bound s i
    simp only [W.mass]
    omega

def walkInput (e : Env) (w i u off : ℕ) :=
  W.pair (matrix (e.data.graphs[i]?.getD #[]))
    (.pair (vector (e.data.get w off).2) (.pair (.nat u) (nums (List.range e.t))))

theorem jump_eq (e : Env) (w i u off : ℕ) :
    foldWalk (walkInput e w i u off) = W.nat (jump e w i u off) := by
  let s := walkInput e w i u off
  let v := (e.data.get w off).2
  have step (k x : ℕ) : move s k x = e.data.move i x (v[k]?.getD 0) := by
    simp only [move,s,walkInput,W.fst,W.snd,vector_key,W.num,matrix_key,Input.move,v]
  have fin (n k : ℕ) : walk (e.data.move i) v n k (trajectory s k) = trajectory s (k+n) := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [walk,← step,←trajectory,ih,show k+1+n=k+(n+1) by omega]
  have len : s.snd.snd.snd.list.length = e.t := by simp [s,walkInput,nums,W.snd]
  rw [foldWalk,len]
  have h := fin e.t 0
  rw [zero_add] at h
  exact congrArg W.nat h.symm
end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
