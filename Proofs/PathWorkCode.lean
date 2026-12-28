import JointGeneral
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/- Executable part. Rows and port numbers are zero based. In a block, the
   first preorder cell has the largest column, as in Meter.raw. -/
abbrev Symbol := Mode × Array ℕ
structure Input where
  advice : Array (Array Symbol)
  graphs : Array (Array (Array ℕ))

def Input.get (a : Input) (r j : ℕ) : Symbol :=
  (a.advice[r]?.getD #[])[j]?.getD ((true,true),#[])

def Input.move (a : Input) (i x z : ℕ) :=
  ((a.graphs[i]?.getD #[])[z]?.getD #[])[x]?.getD x

def walk (step : ℕ → ℕ → ℕ) (v : Array ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | t+1, k, x => walk step v t (k+1) (step x (v[k]?.getD 0))

inductive Plan where
  | cut
  | leaf (h x : ℕ)
  | fork (l r : Plan)
  deriving Repr

def plant : ℕ → ℕ → ℕ → Plan
  | h, 0, x => .leaf h x
  | 0, _+1, _ => .cut
  | h+1, j+1, x => .fork (plant h j (2*x)) (plant h (j+1) (2*x+1))

def prefixPlan (j : ℕ) : ℕ → ℕ → ℕ → ℕ → Plan
  | h, 0, x, _ => plant h j x
  | 0, _+1, _, _ => .cut
  | h+1, k+1, x, y =>
    if y%2 = 1 then prefixPlan j h (k+1) (2*x+1) (y/2)
    else prefixPlan j h k (2*x) (y/2)

/-- Arithmetic, array reads, branches and list operations. For a power
    with exponent m charge m+1 steps (iterated multiplication). -/
structure Work where
  xs : List ℕ
  fee : ℕ
  deriving Repr

def Work.add (u : Work) (m : ℕ) : Work := ⟨u.xs,u.fee+m⟩
def Work.join (u v : Work) : Work :=
  ⟨u.xs ++ v.xs,u.fee+v.fee+4*u.xs.length+20⟩

def simple : Plan → ℕ → Work
  | .leaf h x, u => let q := 2^h; ⟨[x*q+u%q],h+12⟩
  | _, _ => ⟨[],4⟩

/-- Reserve width d columns even for a terminal. At a fork, execute both
    subscans and mask their results. Boundary calls always restart the walk. -/
def tile (row : ℕ → Symbol) (step : ℕ → ℕ → ℕ) (u t : ℕ)
    (next : Plan → ℕ → Work) : ℕ → ℕ → Plan → Work
  | 0, a, p => (next p (walk step (row a).2 t 0 u)).add (16*t+16)
  | d+1, a, p =>
    let m := 2^(d+1)-1
    let s := row (a+m+m)
    match p with
    | .fork l r =>
      let L := tile row step u t next d (a+m) l
      let R := tile row step u t next d a r
      (Work.join ⟨if s.1.1 then L.xs else [],L.fee⟩
        ⟨if s.1.2 then R.xs else [],R.fee⟩).add (d+32)
    | _ => (simple p (walk step s.2 t 0 u)).add (16*t+d+32)

def traverse (a : Input) (g t D r : ℕ) : ℕ → Plan → ℕ → Work
  | 0, p, u => simple p u
  | i+1, p, u =>
    match p with
    | .fork _ _ =>
      let q := 2^(D+i*r)
      (tile (a.get (u/q)) (a.move i) (u%q) t
        (traverse a g t D r i) g 0 p).add (D+i*r+16)
    | _ => (simple p u).add 4

/-- Largest successful integer test in [0,N). -/
def search (b a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    if 4*(2^b+2)^n ≤ 4^a*(2^b)^n then n else search b a n

def depth (b P : ℕ) := (3*(2*2^b+1)+20)*P
def rowsize (b P : ℕ) := (P^(b+793+1000)-1).log2 + 1
def blocks (b P : ℕ) := depth b P/P.log2+1
def seedSize (b P : ℕ) := P.log2 + 2*depth b P + blocks b P * rowsize b P
def turnsCount (P : ℕ) := (P^60-1).log2+1

def produce (a : Input) (b P e z : ℕ) : Work :=
  let h := depth b P
  let r := rowsize b P
  let n := blocks b P
  let N := 2*(2^b)*P
  let j := search b (P-e) N
  let q := 2^(h+n*r)
  let root := prefixPlan j h (z/q/2^h) 0 (z/q%2^h)
  (traverse a P.log2 (turnsCount P) h r n root (z%q)).add
    (128*(b+P+h+n*r+2000) + N*(2*b+P+2*N+32) + 32*2^(h+1))

end PathWork
