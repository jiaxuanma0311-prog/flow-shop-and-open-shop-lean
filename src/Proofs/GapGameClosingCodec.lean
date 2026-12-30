import GapGameClosingTotal
namespace SharpFlow.Advice.Eliminate.Closing.Codec

def count : Bits → Option (ℕ × Bits)
  | [] => none
  | false::r => some (0,r)
  | true::r => (count r).map fun x => (x.1+1,x.2)

@[simp] theorem count_ok (n : ℕ) (r : Bits) : count (unary n ++ r) = some (n,r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true::unary n by simp [unary,List.replicate_succ]]
    rw [List.cons_append,count,ih]
    rfl

def port : Bits → Option (Port × Bits)
  | false::b::r => some (.lit b,r)
  | true::false::r => (count r).map fun x => (.key x.1,x.2)
  | true::true::r => (count r).map fun x => (.bit x.1,x.2)
  | _ => none

@[simp] theorem port_ok (p : Port) (r : Bits) : port (p.code ++ r) = some (p,r) := by
  cases p with
  | lit b => rfl
  | key i => simp [Port.code,port]
  | bit i => simp [Port.code,port]

def eqns : ℕ → Bits → Option (List Equation × Bits)
  | 0,r => some ([],r)
  | n+1,r => do
    let (a,r) ← port r
    let (b,r) ← port r
    let (c,r) ← port r
    let (tail,r) ← eqns n r
    return (⟨a,b,c⟩::tail,r)

def code (g : Equation) := g.left.code ++ g.right.code ++ g.output.code
@[simp] theorem eqns_ok (L : List Equation) (r : Bits) :
    eqns L.length (L.flatMap code ++ r) =
      some (L,r) := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.length_cons,List.flatMap_cons,code]
    simp [List.append_assoc,eqns,ih]

def formula (r : Bits) : Option (Formula × Bits) := do
  let (n,r) ← count r
  let (eqs,r) ← eqns n r
  let (p,r) ← port r
  return (⟨eqs,p⟩,r)

@[simp] theorem formula_ok (F : Formula) (r : Bits) :
    formula (F.code ++ r) = some (F,r) := by
  change formula ((unary F.eqs.length ++ F.eqs.flatMap code ++ F.output.code) ++ r) = _
  simp [formula,List.append_assoc]

def payload (r : Bits) : Option (Bits × Bits) := do
  let (n,r) ← count r
  if n ≤ r.length then return (r.take n,r.drop n) else none

@[simp] theorem payload_ok (v r : Bits) :
    payload (unary v.length ++ (v ++ r)) = some (v,r) := by
  simp [payload]

structure Data where
  F : Formula
  x : Bits
  v : Bits
  k : ℕ
  w : Bits

def parse (stream : Bits) : Option Data := do
  let (F,r) ← formula stream
  let (x,r) ← payload r
  let (v,r) ← payload r
  let (k,w) ← count r
  return ⟨F,x,v,k,w⟩

theorem parse_ok (F : Formula) (x v w : Bits) (k : ℕ) :
    parse (F.input x v k ++ w) = some ⟨F,x,v,k,w⟩ := by
  simp [Formula.input,List.append_assoc,parse]

theorem unique : Function.Injective Request.bits := by
  rintro ⟨F,x,v,k,w,h⟩ ⟨G,y,t,l,u,i⟩ eq
  have out := congrArg parse eq
  rw [Request.bits,Request.bits] at out
  dsimp at out
  rw [parse_ok,parse_ok] at out
  cases out
  rfl

#print axioms unique
end SharpFlow.Advice.Eliminate.Closing.Codec
