import LiftPolyEmit
namespace SharpFlow.Advice.Eliminate.LiftPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work LocalWires
open GamePoly GamePoly.Slots SharpFlow.RoutePoly
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6400
variable {D : Class} {m : Native D} {n d : ℕ}
variable {A B I J : Type}


open Wiring
set_option maxHeartbeats 3500000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 9000
set_option exponentiation.threshold 6000

variable {i k a h z : ℕ} {F : Formula} {x v : Bits}
    [Fact (i+2).Prime] (g : Compact F x v k (i+1) a h z)
    (s : Work.Build.Source g.M (2*g.w) a)

def edgeID : (Fin (4*z) → g.M.E) → W :=
  letI := s.eqE
  vec s.state.order.E

def leftID : (Fin (4*z) → g.M.X) → W :=
  letI := s.eqX
  vec s.state.order.X

def rightID : (Fin (4*z) → g.M.Y) → W :=
  letI := s.eqY
  vec s.state.order.Y

theorem edgeID_inj : Function.Injective (edgeID g s) :=
  letI := s.eqE
  vec_inj _

theorem leftID_inj : Function.Injective (leftID g s) :=
  letI := s.eqX
  vec_inj _

theorem rightID_inj : Function.Injective (rightID g s) :=
  letI := s.eqY
  vec_inj _

theorem numbered_ok :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    Assigned s (numberedPorts g s.state) := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  have left : ∀ x, (s.state.order.E.fibre g.M.game.left x).items.length ≤ g.D := by
    intro x
    rw [Work.Index.size]
    convert g.chain.sizes.1 x using 1
    congr!
  have right : ∀ y, (s.state.order.E.fibre g.M.game.right y).items.length ≤ g.D := by
    intro y
    rw [Work.Index.size]
    have bound := (g.chain.sizes.2 y).trans (Nat.pow_le_pow_right g.chain.positive
      (show 24 ≤ 32*a by have := g.chain.large;omega))
    convert bound using 1
    congr!
  exact ports_ok s left right

variable (legal : ∀ y, ∃ l, g.M.game.valid y l)

theorem pins_agree (e : Fin (4*z) → g.M.E) :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    lifted s (numberedPorts g s.state) e =
      ((finish g s.state).enc (numberedPorts g s.state) legal).idx e := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  funext b
  rcases b with (_|⟨_,_|_⟩) <;> rfl

def canonicalDec : DecidableEq (finish g s.state).Tape := by
  letI := s.eqI
  exact inferInstanceAs (DecidableEq (Tape (4*z) g.D s.state.P.I))

theorem realized (dec : DecidableEq (finish g s.state).Tape) :
    letI := s.eqE
    letI := s.eqX
    letI := s.eqY
    letI := s.eqI
    letI := dec
    execute (4*z) (.pair (state s) (ids g.D)) =
      packet (showOrder g s.state s.masks legal) (edgeID g s) (leftID g s) (rightID g s) := by
  letI := s.eqE
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  have eq : dec = canonicalDec g s := Subsingleton.elim _ _
  subst dec
  apply (out_ok s (numbered_ok g s) (4*z)).trans
  have rowEq : expected s (numberedPorts g s.state) =
      edge (showOrder g s.state s.masks legal) (edgeID g s) (leftID g s) (rightID g s) := by
    funext e
    unfold expected
    rw [pins_agree g s legal e]
    rfl
  rw [rowEq]
  rfl

#print axioms realized

end SharpFlow.Advice.Eliminate.LiftPoly
