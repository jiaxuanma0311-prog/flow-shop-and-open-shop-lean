import MatrixWorkGap
import MatrixWorkGates
import RouteMatchingOuter

namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

open SharpFlow.Advice SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered

section
variable {P N : ℕ}
abbrev PathTable := Array (Array (Array ℕ))

def fetch (a : PathTable) (e z j : ℕ) :=
  a[e]?.bind fun r => r[z]?.bind fun p => p[j]?

def Realizes (a : PathTable) (f : Family P (Fin N)) : Prop :=
  ∀ e, e < P → ∀ z : Fin N, ∀ j : Fin (Window.lengthAt P e),
    fetch a e z.val j.val = some (f.path e z j)

def replay (P N J : ℕ) (a : PathTable)
    (ok : ∃ f : Family P (Fin N), f.size = J ∧ Realizes a f) : Family P (Fin N) where
  size := J
  pos := by obtain ⟨f,rfl,_⟩ := ok; exact f.pos
  path e z j := (fetch a e z.val j.val).getD 0
  bounded := by
    obtain ⟨f,rfl,h⟩ := ok
    intro e he z j
    rw [h e he z j]
    exact f.bounded e he z j
  inc := by
    obtain ⟨f,rfl,h⟩ := ok
    intro e he z i j ij
    simp only [h e he z i,h e he z j,Option.getD_some]
    exact f.inc e he z ij

theorem replay_bound {a : PathTable} {f : Family P (Fin N)} {J p d : ℕ} (size : f.size = J)
    (ok : Realizes a f) (bound : ∀ e, e < P → Window.PathBound (f.path e) p d J P)
    (e : ℕ) (he : e < P) :
    Window.PathBound ((replay P N J a ⟨f,size,ok⟩).path e) p d J P := by
  have h : (replay P N J a ⟨f,size,ok⟩).path e = f.path e := by
    funext z j
    simp only [replay,ok e he z j,Option.getD_some]
  rw [h]
  exact bound e he

end

section
variable {t b h z k : ℕ} [Fact (t+1).Prime] {F : Formula} {u v : Bits}
  (g : Compact F u v k t b h z) [DecidableEq g.M.E] [DecidableEq g.M.X]
  [DecidableEq g.M.Y] [DecidableEq g.wires.I] [LinearOrder g.Tape]
  (e : Index g.M.E) (i : Index g.wires.I) (j : Index g.wires.J)
  (c : g.M.X → Gates g.wires.I)
  (ok : ∀ x, (c x).Correct (g.wires.wires.C x))
  (legal : ∀ x, ∃ a, g.M.game.valid x a)
  {Ω : Type} (w : Index Ω)

def readyOrder : Order g.game (g.enc (numbered g e) legal) Ω where
  edges := words e (4*z)
  tape := tape (4*z) g.D i
  pins := pins (4*z) g.D i j
  seeds := w
  gate x := liftGates c g.wires.wires.o g.D x i
  ok x := lift_ok g.wires.wires c ok x i

end

/-- Cache each fibre once in the order of the deduplicated edge list. The fallback extends the
    lookup to all possible arguments. Surjectivity excludes a cache miss. -/
def memo {Y : Type} [DecidableEq Y] {V : Y → Type} (f : ∀ y, V y) :
    List Y → ∀ y, V y
  | [] => f
  | y::ys =>
    let v := f y
    let rest := memo f ys
    fun z => if h : y = z then h ▸ v else rest z

theorem memo_eq {Y : Type} [DecidableEq Y] {V : Y → Type} (f : ∀ y, V y)
    (ys : List Y) : memo f ys = f := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    funext z
    by_cases h : y = z
    · subst z; simp [memo]
    · simp [memo,ih,h]

namespace Order
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}

variable [DecidableEq E] [DecidableEq Ω] [DecidableEq Y]
variable (o : Order G B Ω)

def rights : Index Y where
  items := (o.edges.items.map G.right).dedup
  distinct := List.nodup_dedup _
  covers y := by
    obtain ⟨e,rfl⟩ := G.onto y
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨e,o.edges.covers e,rfl⟩)

def build (H : Provider) (f : Family (t+1) Ω) :=
  o.load (compile H o.inside.items.length (2^13)).1
    (memo (fun y => (compile H (o.outside y).items.length (2^13)).1) o.rights.items) f

def graphs (H : Provider) :=
  price H (2^13) o.inside.items.length +
    (o.rights.items.map fun y => price H (2^13) (o.outside y).items.length).sum

variable [Fintype E] [Fintype I] [Fintype Ω]
omit [DecidableEq J] [DecidableEq X] in
theorem spectral (H : Provider) (f : Family (t+1) Ω) :
    Spectral (o.build H f).inner ∧ ∀ y, Spectral ((o.build H f).outer y) := by
  rw [build,memo_eq]
  exact o.walks H f

variable [Fintype Y] [Fintype J]
omit [DecidableEq J] [DecidableEq X] [DecidableEq Ω] [DecidableEq E] [Fintype J] in
theorem graphs_eq (H : Provider) :
    o.graphs H = walksCost G B H (Start G B) Ω Port := by
  simp only [graphs,list_sum,Index.size,walksCost,Node]

end Order

section
variable {t a p d b h z L k cutoff : ℕ} [Fact (t+1).Prime] {F : Formula} {x v : Bits}
  {A : Algorithm} {j : Scale}
  (g : Compact F x v k t b h z) (p₀ : g.M.game.Ports g.D)
  (legal : ∀ x, ∃ a, g.M.game.valid x a)
  {Ω : Type} [Fintype Ω] [Nonempty Ω]
  [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
  [DecidableEq (Fin (4*z) → g.M.Y)]
  [DecidableEq (Fin (4*z) → g.M.E)] [DecidableEq Ω]
  (o : Order g.game (g.enc p₀ legal) Ω)
  (H : Provider) (f : Family (t+1) Ω)

theorem uniform {q : ℕ}
    (seed : Fintype.card Ω ≤ 2^(a*(t+1))) (prime : t+1 = Prime.row q+2)
    (big : 512 ≤ t+1) (large : L ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) p d f.size (t+1))
    (quality : Guarantees A j L p (denominator h z a d)) :
    let s := o.build H f
    let r := Compact.exponent h z a
    Reply cutoff F x v k (s.data.query s.describes.valid p d A) ∧
      s.choices.count ≤ 2^((r+4)*(t+1)) ∧
      s.fee ≤ 2^((30+15*(r+4))*(t+1)) ∧
      s.fee + o.graphs H ≤ (q+2)^(4*(30+15*(r+4))) + (q+2)^(1+power H (4*r+13)) := by
  intro s r
  have sizes := g.count p₀ legal seed (Z:=Port) (U:=Port) (Fintype.card_fin _) (Fintype.card_fin _)
  have jobsBound : s.count ≤ 2^(r*(t+1)) := s.size.le.trans sizes
  have walks := o.spectral H f
  have main := generated (cutoff:=cutoff) g p₀ legal s seed walks.1 walks.2
    big large hp ratio bound quality
  refine ⟨main.1,main.2,s.exponential jobsBound,Nat.add_le_add (s.polynomial jobsBound prime) ?_⟩
  rw [o.graphs_eq]
  exact walks_fee (T:=g.First p₀ legal) (Z:=Port) (U:=Port) (Ω:=Ω) g.game (g.enc p₀ legal)
    H sizes prime
end
#print axioms uniform
#print axioms readyOrder
end MatrixWork
