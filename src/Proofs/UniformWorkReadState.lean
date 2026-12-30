import UniformWorkReadData

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open Closing.Codec Closing.Codec.Reader

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Scanner

/-- Fixed-size tags distinguish all alternatives within each sum. -/
def mark (n : ℕ) (x : W) : W := .pair (.nat n) x

def esWord (v : Array Equation) := seq (v.toList.map encEquation)

def frameWord (f : Frame) := encFormula (Frame.view f)

def need : Need → W
  | .left es n => mark 0 (.pair (esWord es) (.nat n))
  | .right es n a => mark 1 (.pair (.pair (esWord es) (.nat n)) (encPort a))
  | .out es n a b => mark 2 (.pair (.pair (esWord es) (.nat n))
      (.pair (encPort a) (encPort b)))

def field : Field → W
  | .key f => mark 0 (frameWord f)
  | .prefix f x => mark 1 (.pair (frameWord f) (bits x.toList))

def counter : Counter → W
  | .equations => mark 0 .nil
  | .index w b => mark 1 (.pair (need w) (.bit b))
  | .size u => mark 2 (field u)
  | .missing f x v => mark 3 (.pair (frameWord f) (.pair (bits x.toList) (bits v.toList)))

def state : State → W
  | .count u n => mark 0 (.pair (counter u) (.nat n))
  | .port w => mark 1 (need w)
  | .tag w b => mark 2 (.pair (need w) (.bit b))
  | .copy u n xs => mark 3 (.pair (field u) (.pair (.nat n) (bits xs.toList)))
  | .advice a => mark 4 (encData a.view)

theorem seq_snoc (xs : List W) (x : W) :
    (seq (xs ++ [x])).mass = (seq xs).mass + x.mass + 1 := by
  induction xs with
  | nil => simp [seq,W.mass,Nat.add_comm]
  | cons y ys ih =>
    simp only [List.cons_append,seq,W.mass,ih]
    omega

theorem es_push (es : Array Equation) (e : Equation) :
    (esWord (es.push e)).mass = (esWord es).mass + (encEquation e).mass + 1 := by
  simp [esWord,seq_snoc]

theorem bits_push (xs : Array Bool) (b : Bool) :
    (bits (xs.push b).toList).mass = (bits xs.toList).mass + 2 := by
  simp [bits,codeList,seq_snoc,W.mass,Nat.add_assoc]

private theorem log₀ : Nat.log2 0 = 0 := Nat.log2_zero
private theorem log₁ : Nat.log2 1 = 0 := by
  have e : 1 ≠ 0 := by decide
  have u : Nat.log2 1 < 1 := (Nat.log2_lt e).mpr (by decide)
  have l : ¬ Nat.log2 1 < 0 := fun h =>
    (by decide : ¬ 1 < 2^(0:ℕ)) ((Nat.log2_lt e).mp h)
  omega
private theorem log₂ : Nat.log2 2 = 1 := by
  have e : 2 ≠ 0 := by decide
  have u : Nat.log2 2 < 2 := (Nat.log2_lt e).mpr (by decide)
  have l : ¬ Nat.log2 2 < 1 := fun h =>
    (by decide : ¬ 2 < 2^(1:ℕ)) ((Nat.log2_lt e).mp h)
  omega
private theorem log₃ : Nat.log2 3 = 1 := by
  have e : 3 ≠ 0 := by decide
  have u : Nat.log2 3 < 2 := (Nat.log2_lt e).mpr (by decide)
  have l : ¬ Nat.log2 3 < 1 := fun h =>
    (by decide : ¬ 3 < 2^(1:ℕ)) ((Nat.log2_lt e).mp h)
  omega
private theorem log₄ : Nat.log2 4 = 2 := by
  have e : 4 ≠ 0 := by decide
  have u : Nat.log2 4 < 3 := (Nat.log2_lt e).mpr (by decide)
  have l : ¬ Nat.log2 4 < 2 := fun h =>
    (by decide : ¬ 4 < 2^(2:ℕ)) ((Nat.log2_lt e).mp h)
  omega
attribute [local simp] log₀ log₁ log₂ log₃ log₄

theorem submit_mass (p : Port) (w : Need) :
    (state (submit p w)).mass ≤ (need w).mass + (encPort p).mass + 16 := by
  cases w with
  | left es n =>
    cases n
    · simp [submit,state,need,mark,counter,field,frameWord,Frame.view,encFormula,esWord,W.mass]
      omega
    · rename_i r
      have h := log_up (show r ≤ r+1 by omega)
      simp [submit,state,need,mark,W.mass]
      omega
  | right es n a =>
    simp [submit,state,need,mark,W.mass]
    omega
  | out es n a b =>
    simp only [submit,state,need,mark,W.mass,es_push,encEquation,log₀,log₁,log₂]
    omega

theorem emit_mass (xs : Array Bool) (u : Field) :
    (state (emit xs u)).mass ≤ (field u).mass + (bits xs.toList).mass + 16 := by
  cases u <;> simp [emit,state,counter,field,mark,W.mass] <;> omega

theorem dispatch_mass (u : Counter) (n : ℕ) :
    (state (Reader.dispatch n u)).mass ≤ (counter u).mass + n.log2 + 24 := by
  cases u with
  | equations =>
    simp [Reader.dispatch,state,need,esWord,counter,mark,seq,W.mass]
    omega
  | index w b =>
    refine (submit_mass _ w).trans ?_
    cases b <;> simp [encPort,counter,mark,W.mass] <;> omega
  | size v =>
    cases n with
    | zero =>
      refine (emit_mass #[] v).trans ?_
      simp [counter,mark,W.mass,bits,codeList,seq]; omega
    | succ n =>
      have h := log_up (show n ≤ n+1 by omega)
      simp [Reader.dispatch,state,counter,mark,bits,codeList,seq,W.mass]
      omega
  | missing f x v =>
    simp [Reader.dispatch,state,counter,mark,encData,Parsed.view,frameWord,bits,codeList,seq,W.mass]
    omega

/-- No stored prefix is duplicated. In particular finishing an equation consumes
all three pending ports, and passing an index consumes the counter. -/
theorem next_mass (s : State) (b : Bool) :
    (state (Reader.next s b)).mass ≤ (state s).mass + 32 := by
  cases s with
  | count u n =>
    cases b
    · refine (dispatch_mass u n).trans ?_
      simp [state,mark,W.mass]; omega
    · have t := log_add n 1
      rw [log₁] at t
      simp [Reader.next,state,mark,W.mass]; omega
  | port w =>
    simp [Reader.next,state,mark,W.mass]; omega
  | tag w flag =>
    cases flag
    · refine (submit_mass (.lit b) w).trans ?_
      simp [state,mark,encPort,W.mass]; omega
    · simp [Reader.next,state,mark,counter,W.mass]; omega
  | copy u n xs =>
    cases n with
    | zero =>
      refine (emit_mass (xs.push b) u).trans ?_
      simp only [state,mark,bits_push,W.mass,log₀,log₃]; omega
    | succ n =>
      have h := log_up (show n ≤ n+1 by omega)
      simp only [Reader.next,state,mark,bits_push,W.mass,log₃,Nat.succ_eq_add_one]
      omega
  | advice a =>
    simp only [Reader.next,state,mark,encData,Parsed.view,bits_push,W.mass]
    omega

theorem scan_mass (s : State) (xs : List Bool) :
    (state (xs.foldl Reader.next s)).mass ≤ (state s).mass + 32 * xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons b xs ih =>
    exact (ih (Reader.next s b)).trans (by
      have h := next_mass s b
      rw [List.length_cons]
      omega)

end Scanner

end SharpFlow.Advice.Eliminate.UniformWork
