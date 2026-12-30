import T2.PathRecords

namespace FinalT2.Path
set_option exponentiation.threshold 1100

def cols : ℕ := 10000000000000000

def recordBits (P : ℕ) := g P * cols
def freshBits (P : ℕ) := 25*g P + 13*walk P * cols
def treeFactor : ℕ := 3*(2*2^25+1)+20
def depth (P : ℕ) := treeFactor*P
def blocks (P : ℕ) := depth P / g P + 1
def seedBits (P : ℕ) := P.log2 + 2 * depth P + blocks P * freshBits P
def initialJ (s : ℕ) := Nat.findGreatest
  (fun j => 4*(2^24+1)^j ≤ s*(2^24)^j) (2^25*(s.log2+1))
def capInput (P j n : ℕ) := Nat.findGreatest
  (fun k => (k*(2^24)^j)^denominator ≤ P*((2^24+1)^j)^denominator) n

variable {P : ℕ}

def column (P : ℕ) (hp : 2 ≤ P) (u : ℕ) (i : Fin (segments P hp)) (c : ℕ) : ℕ :=
  let index := u / 2^(25*g P + 13*walk P*c) % countRows P
  (constructed P hp ⟨index, Nat.mod_lt _ (by unfold countRows; positivity)⟩ i).val

def drawSegment (P : ℕ) (hp : 2 ≤ P) (u : ℕ) (i : Fin (segments P hp)) :=
  (List.range cols).foldr (fun c z => column P hp u i.rev c + letters P*z) 0

def tick (P : ℕ) (hp : 2 ≤ P) (n j : ℕ) := (n-1)*j/segments P hp

structure History where
  now : Node
  events : List Change
  finalPort : ℕ
  deriving DecidableEq, Inhabited, Repr

def nextSegment (P : ℕ) (hp : 2 ≤ P) (u n : ℕ) (v : Node)
    (H : History) (i : Fin (segments P hp)) : History :=
  let start := tick P hp n i.val
  let stop := tick P hp n (i.val+1)
  let d := segmentLaw P n start (stop-start) v H.now (decide (i.val+1=segments P hp))
  let a := pick (2^recordBits P) d (drawSegment P hp u i)
  ⟨a.1.now, H.events ++ a.1.rev.reverse, a.2⟩

def decode (P : ℕ) (hp : 2 ≤ P) (v : Node) (u n : ℕ) : History :=
  (List.finRange (segments P hp)).foldl (nextSegment P hp u n v)
    ⟨first (g P) v u,[],0⟩

structure Call where
  node : Node
  count : ℕ
  port : ℕ
  deriving DecidableEq, Inhabited, Repr

def runs (n finalPort : ℕ) : Node → ℕ → List Change → List Call
  | x, start, [] => [⟨x,n-start,finalPort⟩]
  | x, start, y::ys => ⟨x,y.bin.hi-start,y.port⟩::runs n finalPort y.next y.bin.lo ys

def work (P : ℕ) (hp : 2 ≤ P) (v : Node) (u n : ℕ) : List Call :=
  let r := capInput P v.zeros n
  let H := decode P hp v u r
  runs r H.finalPort (first (g P) v u) 0 H.events

/-- Number of unassigned bits at the child depth. The graph has 2^b
vertices and 8192 ports. The same start is used for all children. -/
abbrev PortMap := ℕ → ℕ → ℕ → ℕ

def follow (port : PortMap) (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,x,_ => x
  | l+1,x,z => follow port b l (port b x (z % 2^13)) (z/2^13)

def childSeed (P : ℕ) (port : PortMap) (k u code : ℕ) :=
  let b := depth P + k * freshBits P
  follow port b (walk P) (u / 2^freshBits P % 2^b) code

def leaf (v : Node) (u : ℕ) : List ℕ :=
  if v.zeros = 0 then [v.base + u % 2^v.depth] else []

def traverse (P : ℕ) (hp : 2 ≤ P) (port : PortMap) :
    ℕ → Node → ℕ → ℕ → List ℕ
  | 0,v,u,_ => leaf v u
  | k+1,v,u,n =>
    if v.stop then leaf v u else
    (work P hp v u n).flatMap fun a =>
      traverse P hp port k a.node (childSeed P port k u a.port) a.count

/-- Nature's root selection. Failure to encounter k zeros is distinct
from reaching an ordinary depth-zero terminal. -/
def choose : ℕ → ℕ → ℕ → ℕ → ℕ → Option Node
  | d,0,j,b,_ => some ⟨b,d,j⟩
  | 0,_+1,_,_,_ => none
  | d+1,k+1,j,b,z =>
    if z % 2 = 0 then choose d k j b (z/2)
    else choose d (k+1) j (b+2^d) (z/2)

def raw (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (s u : ℕ) : List ℕ :=
  match choose (depth P) (u % 2^P.log2) (initialJ s) 0 (u/2^P.log2) with
  | none => []
  | some v => traverse P hp port (blocks P) v (u/2^(P.log2+depth P)) (s/2)

def pad (J s : ℕ) (xs : List ℕ) :=
  let all := List.range J
  let used := all.filter (fun i => xs.contains i)
  let extra := (all.filter (fun i => !(xs.contains i))).take (s-used.length)
  (all.filter (fun i => xs.contains i || extra.contains i)).take s

def generated (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (s : ℕ) (u : Fin (2^seedBits P)) :=
  pad (2^depth P) s (raw P hp port s u.val)

theorem choose_range {d k j b z v} (h : choose d k j b z = some v) :
    b ≤ v.base ∧ v.edge ≤ b + 2^d ∧ v.depth ≤ d ∧ v.zeros = j := by
  induction d generalizing k b z with
  | zero =>
    cases k with
    | zero => simp [choose] at h; subst v; simp [Node.edge]
    | succ k => simp [choose] at h
  | succ d ih =>
    cases k with
    | zero => simp [choose] at h; subst v; simp [Node.edge]
    | succ k =>
      rw [choose] at h
      rw [pow_succ]
      have pos : 0 < (2:ℕ)^d := by positivity
      split at h <;> have u := ih h <;> omega

theorem pad_sorted (J s : ℕ) (xs : List ℕ) :
    (pad J s xs).Pairwise (· < ·) ∧ ∀ x ∈ pad J s xs, x < J := by
  unfold pad
  refine ⟨(List.pairwise_lt_range.filter _).sublist (List.take_sublist _ _),?_⟩
  intro x hx
  exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hx)).1

#print axioms choose_range
#print axioms pad_sorted

end FinalT2.Path

