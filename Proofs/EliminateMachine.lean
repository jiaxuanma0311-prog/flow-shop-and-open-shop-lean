import EliminateAdvice

namespace SharpFlow.Advice
namespace Eliminate

/-- A program is a sequence of parallel register updates by NANDs. -/
abbrev Layer := List (Port × Port)
abbrev Program := List Layer

namespace Program

def step (x v : Bits) (L : Layer) :=
  L.map (fun g => nand (read x v g.1) (read x v g.2))

def run (x v : Bits) : Program → Bool
  | [] => atBit v 0
  | L::ls => run x (step x v L) ls

def cost : Program → Nat
  | [] => 0
  | L::ls => L.length + cost ls

def build {α : Type} (f : Port → α) (acc : List α) (next : Net Port)
    (L : Layer) : Net α :=
  match L with
  | [] => next.rename (wire (fun i => f (.key i)) (fun b => f (.lit b)) acc)
  | g::ls => .gate (f g.1) (f g.2)
      (build (some ∘ f) (acc.map some ++ [none]) next ls)

theorem build_size {α : Type} (f : Port → α) (acc : List α) (next : Net Port) (L : Layer) :
    (build f acc next L).size = L.length + next.size := by
  induction L generalizing α with
  | nil => simp [build]
  | cons g ls ih =>
    simp only [build,Net.size,ih,List.length_cons]
    omega

theorem build_eval {α : Type} (f : Port → α) (acc : List α) (next : Net Port) (L : Layer)
    (x v : Bits) (e : α → Bool) (hf : ∀ a, e (f a) = read x v a) :
    (build f acc next L).run e = next.run (read x (acc.map e ++ step x v L)) := by
  induction L generalizing α with
  | nil =>
    rw [build,Net.run_rename, wire_eval _ _ _ _ x (fun i => hf (.key i))
      (fun b => hf (.lit b))]
    simp [step]
  | cons g ls ih =>
    let z := nand (e (f g.1)) (e (f g.2))
    rw [build,Net.run]
    rw [ih (some ∘ f) _ (push z e) (fun a => hf a)]
    have eq : push z e ∘ some = e := rfl
    simp only [List.map_append,List.map_map,eq,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append,step]
    have eq' : push z e none = nand (read x v g.1) (read x v g.2) := by
      simp [push,z,hf]
    rw [eq']

def unroll : Program → Net Port
  | [] => .ret (.bit 0)
  | L::ls => build id [] (unroll ls) L

@[simp] theorem unroll_size (p : Program) : (unroll p).size = cost p := by
  induction p with
  | nil => rfl
  | cons L ls ih => rw [unroll,build_size,ih,cost]

@[simp] theorem unroll_eval (p : Program) (x v : Bits) :
    (unroll p).run (read x v) = run x v p := by
  induction p generalizing v with
  | nil => rfl
  | cons L ls ih =>
    rw [unroll,build_eval id [] (unroll ls) L x v (read x v) (fun _ => rfl),run]
    exact ih _

def fixedInput (p : Program) (pins : List Port) : Net Port :=
  (unroll p).rename (wire (fun _ => .lit false) Port.lit pins)

theorem fixed_eval (p : Program) (pins : List Port) (x v : Bits) :
    (fixedInput p pins).run (read x v) = run [] (pins.map (read x v)) p := by
  rw [fixedInput,Net.run_rename,wire_eval _ _ _ _ []
    (fun i => by simp [read,atBit]) (fun _ => rfl),unroll_eval]

end Program

/-- The gate formula, table and prefix are transmitted with lengths. -/
def unary (n : Nat) : Bits := List.replicate n true ++ [false]

@[simp] theorem unary_length (n : Nat) : (unary n).length = n+1 := by simp [unary]

def Port.code : Port → Bits
  | .lit b => [false,b]
  | .key i => [true,false] ++ unary i
  | .bit i => [true,true] ++ unary i

def Formula.code (F : Formula) : Bits :=
  unary F.eqs.length ++
  F.eqs.flatMap (fun g => g.left.code ++ g.right.code ++ g.output.code) ++ F.output.code

def Formula.input (F : Formula) (x v : Bits) (k : Nat) : Bits :=
  F.code ++ unary x.length ++ x ++ unary v.length ++ v ++ unary k

def Formula.q (F : Formula) (keys n k : Nat) : Nat :=
  F.code.length + 2*keys + 2*n + 3 - k

theorem input_length (F : Formula) (x v : Bits) (k : Nat) :
    (F.input x v k).length = F.q x.length (v.length+k) k := by
  simp only [Formula.input,List.length_append,unary_length,Formula.q]
  omega

def pins (F : Formula) (keys n k : Nat) (t : Bits) : List Port :=
  (F.code ++ unary keys).map Port.lit ++ (List.range keys).map Port.key ++
  (unary (n-k)).map Port.lit ++ (List.range (n-k)).map Port.bit ++
  (unary k ++ t).map Port.lit

theorem all_at (x : Bits) : (List.range x.length).map (atBit x) = x := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp [atBit,h']

theorem pins_eval (F : Formula) (x v t : Bits) (k : Nat) :
    (pins F x.length (v.length+k) k t).map (read x v) = F.input x v k ++ t := by
  have r1 : read x v ∘ Port.lit = id := rfl
  have r2 : read x v ∘ Port.key = atBit x := rfl
  have r3 : read x v ∘ Port.bit = atBit v := rfl
  simp only [pins,Formula.input,List.map_append,List.map_map,r1,r2,r3,
    List.map_id, Nat.add_sub_cancel,all_at,List.append_assoc]

/-- One decision program per input length.  The row is determined by
the length alone.  Rejected advice has a checkable witness. -/
structure Advised where
  row : Nat → Nat
  slots : Nat → Nat
  fits : ∀ m q, q ≤ m → row q < slots m
  width : Nat → Nat
  cert : Nat → Nat
  verifier : Nat → Program
  decision : Nat → Program

namespace Advised
variable (A : Advised)

def limit (a : Nat) : Port → Port
  | .key i => if i < a then .key i else .lit false
  | p => p

theorem limit_read (x v : Bits) : read x v ∘ limit x.length = read x v := by
  funext p
  cases p with
  | lit | bit => rfl
  | key i =>
    by_cases h : i < x.length
    · simp [limit,h]
    · simp [limit,h,read,atBit,List.getElem?_eq_none (show x.length ≤ i by omega)]

def table (i : Nat) : Test :=
  ⟨(Program.unroll (A.verifier i)).rename (limit (A.width i)), A.width i, A.cert i⟩

def valid (i : Nat) (t : Bits) : Prop :=
  t.length = A.width i ∧ ¬ ∃ w : Bits, w.length = A.cert i ∧
    Program.run t w (A.verifier i) = true

theorem valid_iff (i : Nat) (t : Bits) : A.valid i t ↔ (A.table i).good t := by
  by_cases h : t.length = A.width i
  · simp [valid,table,Test.good,Net.run_rename,← h,limit_read]
  · simp [valid,table,Test.good,h]

/-- Both premises concern the given adversarial-table verifier and the
advised SAT procedure.  Neither mentions the two searches. -/
structure Spec : Prop where
  good : ∀ i, ∃ t, A.valid i t
  decision : ∀ (F : Formula) (x v : Bits) (k : Nat) (t : Bits),
    A.valid (A.row (F.input x v k).length) t →
    (Program.run [] (F.input x v k ++ t) (A.decision (F.input x v k).length) = true ↔
      ∃ z : Bits, z.length = k ∧ F.sat x (v++z) = true)

def widths (m : Nat) := (List.range (A.slots m)).map A.width

theorem slot_width (m i : Nat) (hi : i < A.slots m) :
    (A.widths m)[i]?.getD 0 = A.width i := by
  simp [widths,List.getElem?_range,hi]

def ask (F : Formula) (keys n : Nat) (t : List Bits) (k : Nat) : Net Port :=
  let q := F.q keys n k
  let a := t[A.row q]?.getD []
  Program.fixedInput (A.decision q) (pins F keys n k a)

theorem ask_size (F : Formula) (keys n : Nat) (t : List Bits) (k : Nat) :
    (A.ask F keys n t k).size = Program.cost (A.decision (F.q keys n k)) := by
  simp [ask,Program.fixedInput]

def family (s : A.Spec) (F : Formula) (keys n : Nat) : Family F.check n keys where
  widths := A.widths (F.q keys n 0)
  good := A.valid
  plan := A.ask F keys n
  row := fun _ _ k => A.row (F.q keys n k)
  existsRow := by
    intro i hi
    obtain ⟨t,ht⟩ := s.good i
    rw [A.slot_width _ _ (by simpa [widths] using hi)]
    exact ⟨t,ht.1,ht⟩
  inRange := by
    intro x v k _ _
    simp only [widths,List.length_map,List.length_range]
    apply A.fits
    unfold Formula.q
    omega
  decides := by
    rintro t _ x v k rfl rfl h
    have dec := s.decision F x v k (t[A.row (F.q x.length (v.length+k) k)]?.getD [])
    rw [input_length] at dec
    simp only [query,ask,Program.fixed_eval,pins_eval,extension,check_sat]
    exact dec h

def findTable (s : A.Spec) (i : Nat) : Bits :=
  let T := A.table i
  let D := A.family s (encode T.V T.b) T.a (T.b + T.V.size)
  let E := A.family s (encode (T.accept D) T.a) 0 (T.width D)
  T.choose D E

theorem findTable_valid (s : A.Spec) (i : Nat) : A.valid i (A.findTable s i) := by
  rw [A.valid_iff]
  unfold findTable
  apply Test.choose_correct
  obtain ⟨x,hx⟩ := s.good i
  exact ⟨x,(A.valid_iff _ _).mp hx⟩

def solve (s : A.Spec) (F : Formula) (x v : Bits) (k : Nat) : Bool :=
  let q := (F.input x v k).length
  let t := A.findTable s (A.row q)
  Program.run [] (F.input x v k ++ t) (A.decision q)

theorem solve_iff (s : A.Spec) (F : Formula) (x v : Bits) (k : Nat) :
    A.solve s F x v k = true ↔ ∃ z : Bits, z.length = k ∧ F.sat x (v++z) = true :=
  s.decision F x v k _ (A.findTable_valid s _)

theorem sat_without_advice (s : A.Spec) (F : Formula) (n : Nat) :
    A.solve s F [] [] n = true ↔ ∃ w : Bits, w.length = n ∧ F.sat [] w = true :=
  A.solve_iff s F [] [] n

end Advised

end Eliminate
end SharpFlow.Advice

