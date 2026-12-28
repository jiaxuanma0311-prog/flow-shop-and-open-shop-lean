import GapGameTrackParse

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader

/-- Reference semantics for suffixes. These functions are used only
to relate the scanner to the declarative request grammar. -/
def lastField (f : Formula) (x v r : Bits) : Option Data := do
  let (k,w) ← count r
  return ⟨f,x,v,k,w⟩

def second (f : Formula) (x r : Bits) : Option Data := do
  let (v,r) ← payload r
  lastField f x v r

def first (f : Formula) (r : Bits) : Option Data := do
  let (x,r) ← payload r
  second f x r

def pending (es : Array Equation) (n : ℕ) (r : Bits) : Option Data := do
  let (tail,r) ← eqns n r
  let (p,r) ← port r
  first ⟨es.toList ++ tail,p⟩ r

def supplied (p : Port) (r : Bits) : Need → Option Data
  | .left es 0 => first ⟨es.toList,p⟩ r
  | .left es (n+1) => do
    let (b,r) ← port r
    let (c,r) ← port r
    pending (es.push ⟨p,b,c⟩) n r
  | .right es n a => do
    let (c,r) ← port r
    pending (es.push ⟨a,p,c⟩) n r
  | .out es n a b => pending (es.push ⟨a,b,p⟩) n r

def waiting (w : Need) (r : Bits) : Option Data := do
  let (p,r) ← port r
  supplied p r w

theorem waiting_left (es : Array Equation) (n : ℕ) (r : Bits) :
    waiting (.left es n) r = pending es n r := by
  cases n with
  | zero =>
    simp [waiting,supplied,pending,eqns]
  | succ n =>
    simp only [waiting,pending,eqns,supplied]
    cases port r with
    | none => rfl
    | some a =>
      rcases a with ⟨p,r⟩
      simp only [Option.bind_eq_bind,Option.some_bind]
      cases port r with
      | none => rfl
      | some a =>
        rcases a with ⟨b,r⟩
        simp only [Option.bind_eq_bind,Option.some_bind]
        cases port r with
        | none => rfl
        | some a =>
          rcases a with ⟨c,r⟩
          simp only [Option.bind_eq_bind,Option.some_bind]
          cases eqns n r with
          | none => rfl
          | some a =>
            rcases a with ⟨l,r⟩
            simp

def filled (v r : Bits) : Field → Option Data
  | .key f => second (Frame.view f) v r
  | .prefix f x => lastField (Frame.view f) x.toList v r

def bytes (u : Field) (n : ℕ) (xs r : Bits) : Option Data :=
  if n ≤ r.length then filled (xs ++ r.take n) (r.drop n) u else none

def counted (n : ℕ) (r : Bits) : Counter → Option Data
  | .equations => pending #[] n r
  | .index w b => supplied (if b then .bit n else .key n) r w
  | .size u => bytes u n [] r
  | .missing f x v => some ⟨Frame.view f,x.toList,v.toList,n,r⟩

def rest (r : Bits) : State → Option Data
  | .count u n => do
    let (a,r) ← count r
    counted (n+a) r u
  | .port w => waiting w r
  | .tag w b => waiting w (b::r)
  | .copy u n xs => bytes u (n+1) xs.toList r
  | .advice a => some {a.view with w := a.advice.toList ++ r}

theorem rest_initial (r : Bits) : rest r initial = parse r := by
  simp only [initial,rest,counted,pending,first,second,lastField,parse,formula]
  cases count r with
  | none => rfl
  | some a =>
    rcases a with ⟨n,r⟩
    simp only [Option.bind_eq_bind,Option.some_bind,Nat.zero_add]
    cases eqns n r with
    | none => rfl
    | some a =>
      rcases a with ⟨l,r⟩
      simp only [Option.bind_eq_bind,Option.some_bind]
      cases port r with
      | none => rfl
      | some a =>
        rcases a with ⟨p,r⟩
        simp [first,second,lastField]

end SharpFlow.Advice.Eliminate.Closing.Codec.Reader
