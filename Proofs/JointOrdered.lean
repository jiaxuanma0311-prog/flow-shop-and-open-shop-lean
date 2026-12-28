import JointTagDecision
import CheckWorkDim

namespace SharpFlow.Advice.Eliminate.Wiring.Ordered
open Sampling.Flexible.Tagged
set_option maxHeartbeats 500000

/-- Number the intermediate wires backwards from the current gate.
Input numbers always refer to the original word. -/
inductive Wire where
  | lit (b : Bool)
  | input (i : ℕ)
  | back (i : ℕ)

inductive Op where
  | inv | both | either

structure Entry where
  op : Op
  left : Wire
  right : Wire

structure Table where
  rows : List Entry
  out : Wire

def add {α : Type} (x : α) (env : Wire → α) : Wire → α
  | .back 0 => x
  | .back (i+1) => env (.back i)
  | w => env w

def first : Wire → Port
  | .lit b => .lit b
  | .input i => .bit i
  | .back _ => .lit false

def Op.apply : Op → Bool → Bool → Bool
  | .inv, x, _ => !x
  | .both, x, y => x && y
  | .either, x, y => x || y

def value (out : Wire) : List Entry → (Wire → Bool) → Bool
  | [], f => f out
  | h :: t, f => value out t (add (h.op.apply (f h.left) (f h.right)) f)

def Table.eval (T : Table) (x : Bits) := value T.out T.rows (read [] x ∘ first)

/-- No substitution into the tail. Emit one, two or three consecutive
NANDs, and expose just the last of these to the remaining input rows. -/
def compile (out : Wire) : {α : Type} → List Entry → (Wire → α) → Net α
  | _, [], f => .ret (f out)
  | _, h :: t, f =>
    let a := f h.left
    let b := f h.right
    match h.op with
    | .inv => .gate a a (compile out t (add none (some ∘ f)))
    | .both => .gate a b (.gate none none
        (compile out t (add none (some ∘ some ∘ f))))
    | .either => .gate a a (.gate (some b) (some b) (.gate (some none) none
        (compile out t (add none (some ∘ some ∘ some ∘ f)))))

theorem run (out : Wire) {α : Type} (t : List Entry) (f : Wire → α) (r : α → Bool) :
    (compile out t f).run r = value out t (r ∘ f) := by
  induction t generalizing α with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨o,a,b⟩
    cases o <;> simp only [compile,Net.run,ih,value] <;>
      apply congrArg (value out t) <;> funext i <;> cases i with
    | back j => cases j <;> simp [add,push,nand,Op.apply]
    | _ => rfl

def Op.width : Op → ℕ
  | .inv => 1
  | .both => 2
  | .either => 3

theorem count (out : Wire) {α : Type} (t : List Entry) (f : Wire → α) :
    (compile out t f).size = (t.map (fun h => h.op.width)).sum := by
  induction t generalizing α with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨o,a,b⟩
    cases o <;> simp only [compile,Net.size,ih,List.map_cons,List.sum_cons,Op.width] <;> omega

def Table.net (T : Table) := compile T.out T.rows first

theorem size (T : Table) : T.net.size ≤ 3*T.rows.length := by
  rw [Table.net,count]
  induction T.rows with
  | nil => simp
  | cons h t ih =>
    have cap : h.op.width ≤ 3 := by cases h.op <;> decide
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

end SharpFlow.Advice.Eliminate.Wiring.Ordered
