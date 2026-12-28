import UniformWorkReadState

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open Closing.Codec Closing.Codec.Reader

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace Scanner


def ifEq (x : W) (n : ℕ) (yes no : W) : W :=
  if x = .nat n then yes else no

def pred (x : W) : W := .nat (x.num - 1)
def snoc (x v : W) : W := seq (x.list ++ [v])

def submitW (p w : W) : W :=
  let z := w.snd
  ifEq w.fst 0
    (ifEq z.snd 0
      (mark 0 (.pair (mark 2 (mark 0 (.pair z.fst p))) (.nat 0)))
      (mark 1 (mark 1 (.pair (.pair z.fst (pred z.snd)) p))))
    (ifEq w.fst 1
      (mark 1 (mark 2 (.pair z.fst (.pair z.snd p))))
      (mark 1 (mark 0 (.pair (snoc z.fst.fst (.pair z.snd.fst (.pair z.snd.snd p)))
         z.fst.snd))))

def emitW (xs u : W) : W :=
  ifEq u.fst 0
    (mark 0 (.pair (mark 2 (mark 1 (.pair u.snd xs))) (.nat 0)))
    (mark 0 (.pair (mark 3 (.pair u.snd.fst (.pair u.snd.snd xs))) (.nat 0)))

def dispatchW (n u : W) : W :=
  let v := u.snd
  ifEq u.fst 0 (mark 1 (mark 0 (.pair .nil n)))
    (ifEq u.fst 1 (submitW (if v.snd.ok then mark 2 n else mark 1 n) v.fst)
      (ifEq u.fst 2 (ifEq n 0 (emitW .nil v) (mark 3 (.pair v (.pair (pred n) .nil))))
        (mark 4 (.pair .nil (.pair v.fst (.pair v.snd.fst (.pair v.snd.snd n)))))))

def stepW (x : W) : W :=
  let tag := x.fst.fst
  let v := x.fst.snd
  let b := x.snd
  ifEq tag 0
    (if b.ok then mark 0 (.pair v.fst (.nat (v.snd.num + 1))) else dispatchW v.snd v.fst)
    (ifEq tag 1 (mark 2 (.pair v b))
      (ifEq tag 2
        (if v.snd.ok then mark 0 (.pair (mark 1 (.pair v.fst b)) (.nat 0))
         else submitW (mark 0 b) v.fst)
        (ifEq tag 3
          (ifEq v.snd.fst 0
            (emitW (snoc v.snd.snd b) v.fst)
            (mark 3 (.pair v.fst (.pair (pred v.snd.fst) (snoc v.snd.snd b)))))
          (mark 4 (.pair (snoc v.fst b) v.snd)))))

def finishW (x : W) : W := ifEq x.fst 4 x.snd .nil

theorem submit_ok (p : Port) (w : Need) :
    submitW (encPort p) (need w) = state (Reader.submit p w) := by
  cases w with
  | left es n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp [submitW,need,mark,ifEq,W.fst,W.snd,Reader.submit,state,pred,W.num]
  | right => rfl
  | out =>
    simp [submitW,need,mark,ifEq,W.fst,W.snd,Reader.submit,state,
      snoc,esWord,encEquation]

theorem emit_ok (xs : Array Bool) (u : Field) :
    emitW (bits xs.toList) (field u) = state (Reader.emit xs u) := by
  cases u <;> rfl

theorem dispatch_ok (n : ℕ) (u : Counter) :
    dispatchW (.nat n) (counter u) = state (Reader.dispatch n u) := by
  cases u with
  | equations => rfl
  | index w b =>
    cases b
    · exact submit_ok (.key n) w
    · exact submit_ok (.bit n) w
  | size f =>
    cases n with
    | zero => exact emit_ok #[] f
    | succ n =>
      simp [dispatchW,counter,mark,ifEq,W.fst,W.snd,Reader.dispatch,state,
        pred,W.num,bits,codeList,seq]
  | missing => rfl

theorem snoc_bits (xs : Array Bool) (b : Bool) :
    snoc (bits xs.toList) (.bit b) = bits (xs.push b).toList := by
  simp [snoc,bits,codeList]

theorem step_ok (s : State) (b : Bool) :
    stepW (.pair (state s) (.bit b)) = state (Reader.next s b) := by
  cases s with
  | count u n =>
    cases b
    · exact dispatch_ok n u
    · rfl
  | port => rfl
  | tag w flag =>
    cases flag
    · exact submit_ok (.lit b) w
    · rfl
  | copy u n xs =>
    cases n with
    | zero =>
      change emitW (snoc (bits xs.toList) (.bit b)) (field u) = _
      rw [snoc_bits]
      exact emit_ok _ _
    | succ n =>
      simp [stepW,state,mark,ifEq,W.fst,W.snd,Reader.next,pred,W.num,snoc,bits,codeList]
  | advice a =>
    simp [stepW,state,mark,ifEq,W.fst,W.snd,Reader.next,encData,Parsed.view,snoc,bits,codeList]

theorem finish_ok (s : State) :
    finishW (state s) = ((Reader.result s).map (fun b => encData b.view)).getD W.nil := by
  cases s <;> rfl

theorem fold_ok (s : State) (xs : List Bool) :
    xs.foldl (fun w b => stepW (.pair w (.bit b))) (state s) =
      state (xs.foldl Reader.next s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.foldl_cons,step_ok,ih]

end Scanner

end SharpFlow.Advice.Eliminate.UniformWork
