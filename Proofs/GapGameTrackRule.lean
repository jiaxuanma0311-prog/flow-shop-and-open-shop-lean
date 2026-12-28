import GapGameClosingCompare

namespace SharpFlow.Advice.Eliminate.Closing.Track
noncomputable section
open scoped Classical

/-- A synchronous one-sided tape. A left read at the origin reads the
origin itself. Local bits have arbitrary Boolean update functions. -/
structure Rule (K : Type) where
  input : K → Init
  update : K → (Move × K → Bool) → Bool
  leftOut : K
  rightOut : K

variable {K : Type}
def Rule.state (R : Rule K) (q n : ℕ) (x : Bits) : ℕ → ℕ → K → Bool
  | 0,i,k => (R.input k).value q n i x
  | t+1,i,k => R.update k (fun z => state R q n x t (z.1.index i) z.2)

def flip : Init → Init
  | .input => .inverse
  | .inverse => .input
  | .origin => .notOrigin
  | .notOrigin => .origin
  | .split => .notSplit
  | .notSplit => .split
  | .last => .notLast
  | .notLast => .last
  | .bit b => .bit (!b)

theorem flip_value (q n i : ℕ) (x : Bits) (a : Init) :
    (flip a).value q n i x = !(a.value q n i x) := by
  cases a <;> simp [flip,Init.value,Init.atPos,read]

/-- The second coordinate selects the literal or its complement. With
no source bit the same two tracks provide the constants. -/
abbrev Rail (K : Type) := Option K × Bool
def wire (v : K → Bool) : Rail K → Bool
  | (none,b) => b
  | (some k,b) => if b then v k else !(v k)

def Rule.boot (R : Rule K) : Rail K → Init
  | (none,b) => .bit b
  | (some k,b) => if b then R.input k else flip (R.input k)

theorem Rule.boot_eq (R : Rule K) (q n i : ℕ) (x : Bits) (k : Rail K) :
    (R.boot k).value q n i x = wire (R.state q n x 0 i) k := by
  rcases k with ⟨_|k,b⟩
  · rfl
  · cases b <;> simp [boot,wire,state,flip_value]

abbrev Atom (K : Type) := Move × Rail K
def voltage (v : Move × K → Bool) (a : Atom K) :=
  wire (fun k => v (a.1,k)) a.2

/-- Every branch of a depth-d tree has exactly d NAND gates. -/
def Tree (K : Type) : ℕ → Type
  | 0 => Atom K
  | d+1 => Tree K d × Tree K d

def eval (v : Atom K → Bool) : (d : ℕ) → Tree K d → Bool
  | 0,p => v p
  | d+1,p => nand (eval v d p.1) (eval v d p.2)

def repeatLeaf (a : Atom K) : (d : ℕ) → Tree K (2*d)
  | 0 => a
  | d+1 =>
    let t := repeatLeaf a d
    ((t,t),(t,t))

@[simp] theorem repeat_eval (v : Atom K → Bool) (a : Atom K) (d : ℕ) :
    eval v (2*d) (repeatLeaf a d) = v a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change nand (nand (eval v (2*d) (repeatLeaf a d)) (eval v (2*d) (repeatLeaf a d)))
      (nand (eval v (2*d) (repeatLeaf a d)) (eval v (2*d) (repeatLeaf a d))) = _
    simp [ih,nand]

abbrev Local (K : Type) := (Move × K → Bool) → Bool
def plug (f : Local K) (a : Move × K) (b : Bool) : Local K :=
  fun v => f (fun j => if j = a then b else v j)

/-- Shannon expansion. A selector has depth two and all selected data
and selector literals are delayed to the same depth. -/
def shannon : (xs : List (Move × K)) → Local K → Tree K (2*xs.length)
  | [], f => (.stay,none,f (fun _ => false))
  | a::xs,f =>
    ((repeatLeaf (a.1,some a.2,true) xs.length,shannon xs (plug f a true)),
     (repeatLeaf (a.1,some a.2,false) xs.length,shannon xs (plug f a false)))

theorem shannon_eval (xs : List (Move × K)) (f : Local K) (v : Move × K → Bool)
    (determined : ∀ u w : Move × K → Bool, (∀ j ∈ xs, u j = w j) → f u = f w) :
    eval (voltage v) (2*xs.length) (shannon xs f) = f v := by
  induction xs generalizing f with
  | nil => exact determined (fun _ => false) v (by simp)
  | cons a xs ih =>
    have h (b : Bool) :
        eval (voltage v) (2*xs.length) (shannon xs (plug f a b)) = plug f a b v := by
      apply ih
      intro u w agree
      apply determined
      intro j hj
      split
      · rfl
      · rename_i neq
        exact agree j ((List.mem_cons.mp hj).resolve_left neq)
    have key : plug f a (v a) v = f v := by
      unfold plug
      congr 1
      funext j
      split
      · rename_i hj; rw [hj]
      · rfl
    change nand
      (nand (eval (voltage v) (2*xs.length) (repeatLeaf (a.1,some a.2,true) xs.length))
        (eval (voltage v) (2*xs.length) (shannon xs (plug f a true))))
      (nand (eval (voltage v) (2*xs.length) (repeatLeaf (a.1,some a.2,false) xs.length))
        (eval (voltage v) (2*xs.length) (shannon xs (plug f a false)))) = _
    rw [repeat_eval,repeat_eval,h,h]
    cases hv : v a <;> simp [voltage,wire,hv,nand] at key ⊢ <;> exact key

instance moveFintype : Fintype Move :=
  Fintype.ofList [.left,.stay,.right] (by intro x; cases x <;> simp)
variable [Fintype K]

instance treeFintype (d : ℕ) : Fintype (Tree K d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype (Atom K))
  | succ d ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Tree K d × Tree K d))

def sources (K : Type) [Fintype K] : List (Move × K) := Finset.univ.toList
def height (K : Type) [Fintype K] := 2*(sources K).length+1
def period (K : Type) [Fintype K] := height K + 1

def Rule.top (R : Rule K) (k : Rail K) : Tree K (period K) :=
  let t := shannon (sources K) (fun v => wire (fun j => R.update j v) k)
  ((t,t),(t,t))

theorem Rule.top_eval (R : Rule K) (k : Rail K) (v : Move × K → Bool) :
    eval (voltage v) (period K) (R.top k) = wire (fun j => R.update j v) k := by
  let f : Local K := fun u => wire (fun j => R.update j u) k
  let t := shannon (sources K) f
  have eq : eval (voltage v) (2*(sources K).length) t = f v := by
    apply shannon_eval
    intro u w agree
    exact congrArg f (funext fun j => agree j (by simp [sources]))
  let b := eval (voltage v) (2*(sources K).length) t
  change nand (nand b b) (nand b b) = f v
  simpa only [nand,Bool.and_self,Bool.not_not] using eq
end
end SharpFlow.Advice.Eliminate.Closing.Track
