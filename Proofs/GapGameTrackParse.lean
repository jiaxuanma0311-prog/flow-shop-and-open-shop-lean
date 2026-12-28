import GapGameClosingCodec

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader

/-- Array representation. Conversion to lists is a specification map,
not a traversal executed by the scanner. -/
abbrev Frame := Array Equation × Port
def Frame.view (f : Frame) : Formula := ⟨f.1.toList,f.2⟩

structure Parsed where
  form : Frame
  x : Array Bool
  v : Array Bool
  k : ℕ
  advice : Array Bool

def Parsed.view (s : Parsed) : Data :=
  ⟨Frame.view s.form,s.x.toList,s.v.toList,s.k,s.advice.toList⟩

/-- The counter in left is the number of pending equations. Once it
vanishes, the next port is the formula output. -/
inductive Need
  | left (es : Array Equation) (n : ℕ)
  | right (es : Array Equation) (n : ℕ) (a : Port)
  | out (es : Array Equation) (n : ℕ) (a b : Port)

inductive Field
  | key (f : Frame)
  | prefix (f : Frame) (x : Array Bool)

inductive Counter
  | equations
  | index (w : Need) (bit : Bool)
  | size (field : Field)
  | missing (f : Frame) (x v : Array Bool)

inductive State
  | count (u : Counter) (a : ℕ)
  | port (w : Need)
  | tag (w : Need) (flag : Bool)
  | copy (field : Field) (remainingAfterNext : ℕ) (buffer : Array Bool)
  | advice (a : Parsed)

def initial := State.count .equations 0

def submit (p : Port) : Need → State
  | .left es 0 => .count (.size (.key (es,p))) 0
  | .left es (n+1) => .port (.right es n p)
  | .right es n a => .port (.out es n a p)
  | .out es n a b => .port (.left (es.push ⟨a,b,p⟩) n)

def emit (buf : Array Bool) : Field → State
  | .key f => .count (.size (.prefix f buf)) 0
  | .prefix f x => .count (.missing f x buf) 0

def dispatch (n : ℕ) : Counter → State
  | .equations => .port (.left #[] n)
  | .index w b => submit (if b then .bit n else .key n) w
  | .size u => match n with
    | 0 => emit #[] u
    | r+1 => .copy u r #[]
  | .missing f x v => .advice ⟨f,x,v,n,#[]⟩

/-- All branches inspect just one input bit. At most one data record
is appended. No input length test, slicing, or second pass is used. -/
def next : State → Bool → State
  | .count u n,true => .count u (n+1)
  | .count u n,false => dispatch n u
  | .port w,b => .tag w b
  | .tag w false,b => submit (.lit b) w
  | .tag w true,b => .count (.index w b) 0
  | .copy u 0 xs,b => emit (xs.push b) u
  | .copy u (r+1) xs,b => .copy u r (xs.push b)
  | .advice a,b => .advice {a with advice := a.advice.push b}

def result : State → Option Parsed
  | .advice a => some a
  | _ => none

inductive Label
  | equationCount | portFirst | portSecond | index
  | keySize | keyBits | prefixSize | prefixBits | missing | advice
  deriving DecidableEq

def label : State → Label
  | .count .equations _ => .equationCount
  | .count (.index _ _) _ => .index
  | .count (.size (.key _)) _ => .keySize
  | .count (.size (.prefix _ _)) _ => .prefixSize
  | .count (.missing _ _ _) _ => .missing
  | .port _ => .portFirst
  | .tag _ _ => .portSecond
  | .copy (.key _) _ _ => .keyBits
  | .copy (.prefix _ _) _ _ => .prefixBits
  | .advice _ => .advice

structure Log where
  state : State
  tags : Array Label
  steps : ℕ

/-- One clock tick is one finite control transition, one input read,
one tag write and at most one append into a preallocated data array.
The final test uses one further tick. -/
def run : State → Array Label → Bits → Log
  | u,a,[] => ⟨u,a,1⟩
  | u,a,b::r =>
    let w := run (next u b) (a.push (label u)) r
    {w with steps := w.steps+1}

def scan (x : Bits) := run initial #[] x

theorem precise (u : State) (a : Array Label) (r : Bits) :
    (run u a r).state = r.foldl next u ∧
    (run u a r).steps = r.length+1 ∧
    (run u a r).tags.size = a.size+r.length := by
  induction r generalizing u a with
  | nil => simp [run]
  | cons b r ih =>
    obtain ⟨state,cost,tags⟩ := ih (next u b) (a.push (label u))
    refine ⟨state, congrArg Nat.succ cost, ?_⟩
    rw [run]
    simp only [tags,Array.size_push,List.length_cons]
    omega

theorem clock (r : Bits) :
    (scan r).steps = r.length+1 ∧ (scan r).tags.size = r.length := by
  simpa [scan] using (precise initial #[] r).2

/-- The tag of any input bit depends only on the preceding prefix. -/
theorem tag_at (u : State) (a : Array Label) (p : Bits) (b : Bool) (r : Bits) :
    (run u a (p ++ b::r)).tags[a.size+p.length]? = some (label (p.foldl next u)) := by
  have keep (s : State) (buf : Array Label) (xs : Bits) (i : ℕ) (hi : i < buf.size) :
      (run s buf xs).tags[i]? = buf[i]? := by
    induction xs generalizing s buf with
    | nil => rfl
    | cons d ds ih =>
      rw [run]
      change (run _ (buf.push (label s)) ds).tags[i]? = _
      rw [ih (next s d) (buf.push (label s)) (by simp;omega)]
      simp [Array.getElem?_push,hi,ne_of_lt hi]
  induction p generalizing u a with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.add_zero,List.foldl_nil,run]
    rw [keep _ _ _ _ (by simp)]
    simp
  | cons d ds ih =>
    simp only [List.cons_append,List.foldl_cons,List.length_cons,run]
    rw [show a.size+(ds.length+1) = (a.push (label u)).size+ds.length by simp;omega]
    exact ih _ _

end SharpFlow.Advice.Eliminate.Closing.Codec.Reader
