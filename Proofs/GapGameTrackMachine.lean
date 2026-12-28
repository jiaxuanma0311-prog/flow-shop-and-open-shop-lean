import GapGameTrackRule

namespace SharpFlow.Advice.Eliminate.Closing.Track
noncomputable section
open scoped Classical
variable {K : Type} [Fintype K]

/-- Every gate has a local level, a target rail and a pair of child
expressions. The target determines the initial value during pipeline fill. -/
abbrev Site (K : Type) [Fintype K] :=
  Σ d : Fin (period K), Rail K × Tree K (d.val+1)

def site (k : Rail K) (d : ℕ) (hd : d < period K) (p : Tree K (d+1)) : Site K :=
  ⟨⟨d,hd⟩,k,p⟩

def Rule.root (R : Rule K) (k : Rail K) : Site K :=
  site k (height K) (Nat.lt_succ_self _) (R.top k)

def Rule.link (R : Rule K) (k : Rail K) :
    (d : ℕ) → d < period K → Tree K d → Move × Site K
  | 0,_,a => (a.1,R.root a.2)
  | d+1,h,p => (.stay,site k d (by omega) p)

def delay (a : Init) : ℕ → Init
  | 0 => a
  | d+1 => flip (delay a d)

def num (K : Type) [Fintype K] := Fintype.equivFin (Site K)

def Rule.connect (R : Rule K) (s : Site K) (side : Bool) :=
  let p := s.2.2
  let z := R.link s.2.1 s.1.val s.1.isLt (if side then p.1 else p.2)
  (z.1,num K z.2)

def Rule.compile (R : Rule K) : Machine where
  w := Fintype.card (Site K)
  boot := fun i =>
    let s := (num K).symm i
    delay (R.boot s.2.1) (s.1.val+1)
  fst := fun i => R.connect ((num K).symm i) true
  snd := fun i => R.connect ((num K).symm i) false
  lhs := num K (R.root (some R.leftOut,true))
  rhs := num K (R.root (some R.rightOut,true))

namespace Rule
variable (R : Rule K) (q n : ℕ) (x : Bits)
def signal (t i : ℕ) (s : Site K) :=
  R.compile.stage q n x t i (num K s)

def incoming (t i : ℕ) (k : Rail K) (d : ℕ) (h : d < period K) (p : Tree K d) :=
  let z := R.link k d h p
  R.signal q n x t (z.1.index i) z.2

theorem first (i : ℕ) (k : Rail K) (d : ℕ) (h : d < period K) (p : Tree K (d+1)) :
    R.signal q n x 0 i (site k d h p) =
      (delay (R.boot k) (d+1)).value q n i x := by
  let s := site k d h p
  change (delay (R.boot ((num K).symm (num K s)).2.1)
    (((num K).symm (num K s)).1.val+1)).value q n i x = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem next (t i : ℕ) (k : Rail K) (d : ℕ) (h : d < period K) (p : Tree K (d+1)) :
    R.signal q n x (t+1) i (site k d h p) =
      nand (R.incoming q n x t i k d h p.1) (R.incoming q n x t i k d h p.2) := by
  let s := site k d h p
  let send (a : Site K) (side : Bool) :=
    R.compile.stage q n x t ((R.connect a side).1.index i) (R.connect a side).2
  change nand (send ((num K).symm (num K s)) true) (send ((num K).symm (num K s)) false) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem fill (i : ℕ) (k : Rail K) (d : ℕ) (h : d < period K)
    (p : Tree K (d+1)) (t : ℕ) (early : t < d+1) :
    R.signal q n x t i (site k d h p) =
      (delay (R.boot k) (d+1)).value q n i x := by
  induction t generalizing d with
  | zero => exact R.first q n x i k d h p
  | succ t ih =>
    cases d with
    | zero => omega
    | succ d =>
      have hd : d < period K := by omega
      rw [next]
      change nand (R.signal q n x t i (site k d hd p.1))
        (R.signal q n x t i (site k d hd p.2)) = _
      rw [ih d hd _ (by omega),ih d hd _ (by omega), show delay (R.boot k) (d+1+1) = flip (delay (R.boot k) (d+1)) by rfl, flip_value]
      simp [nand]

def previous (t i : ℕ) (a : Atom K) :=
  R.signal q n x t (a.1.index i) (R.root a.2)

theorem propagate (i : ℕ) (k : Rail K) (d : ℕ) (h : d < period K)
    (p : Tree K (d+1)) (t : ℕ) :
    R.signal q n x (t+(d+1)) i (site k d h p) =
      eval (R.previous q n x t i) (d+1) p := by
  induction d with
  | zero =>
    rw [next]
    rfl
  | succ d ih =>
    have hd : d < period K := by omega
    rw [← Nat.add_assoc, next]
    change nand (R.signal q n x (t+(d+1)) i (site k d hd p.1))
      (R.signal q n x (t+(d+1)) i (site k d hd p.2)) = _
    rw [ih hd p.1,ih hd p.2]
    rfl
end Rule
end
end SharpFlow.Advice.Eliminate.Closing.Track
