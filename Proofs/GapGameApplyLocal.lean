import GapGameApplyDescription
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
variable {M : Bundle} {T a : ℕ}

def Covered (M : Bundle) := ∀ x : M.X, Nonempty (Tight.Old M x)

theorem first (F : SharpFlow.Advice.Eliminate.Formula)
    (x v : SharpFlow.Advice.Bits) (k : ℕ) :
    Covered (base (SharpFlow.Advice.Eliminate.predicate F x v k)) := by
  rintro ⟨⟩
  exact ⟨⟨(0 : Fin (k+1)),rfl⟩⟩

theorem next {u h : ℕ} (r : M.Input u a h) (hu : 16 ≤ u) :
    Covered (r.next hu) := by
  rintro ⟨ρ,y⟩
  obtain ⟨e,he⟩ := M.game.onto y
  let i : Port u := ⟨0,by positivity⟩
  let j := Classical.arbitrary r.J
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective
    (M.game.fromPort_inj r.D r.step r.perm i) (j,e,ρ)
  refine ⟨⟨(i,(0 : ZMod r.q),w),?_⟩⟩
  change r.D.compose.left (r.D.compose.fromPort r.step w i) = (ρ,y)
  change r.D.compose.fromPort r.step w i = _ at hw
  rw [hw]
  exact Prod.ext rfl he

structure Deck (n A : ℕ) where
  R : Type
  J : Type
  S : Type
  Z : Type
  [fr : Fintype R]
  [fj : Fintype J]
  [fs : Fintype S]
  [fz : Fintype Z]
  [nr : Nonempty R]
  [nj : Nonempty J]
  [ns : Nonempty S]
  [nz : Nonempty Z]
  proof : Fintype.card Z ≤ n^A
  random : Fintype.card R ≤ n^A
  alphabet : Fintype.card S ≤ n^A
  queries : Fintype.card J ^ 32 ≤ n

attribute [instance] Deck.fr Deck.fj Deck.fs Deck.fz Deck.nr Deck.nj Deck.ns Deck.nz

/-- Coordinate-level semantic part of Definition 10.2. The caps
    can be the actual maxima of agreements, zero on the empty set. -/
structure Local {n A : ℕ} (D : Deck n A) (T : ℕ)
    {X S : Type} [Fintype X] (accept : (X → S) → Prop) where
  ask : X → D.R → D.J → D.Z
  dec : X → D.R → (D.J → D.S) → Option S
  perfect : ∀ y, accept y → ∃ f : D.Z → D.S,
    ∀ i r, dec i r (fun j => f (ask i r j)) = some (y i)
  robust : ∀ f : D.Z → D.S, ∃ (Y : Fin (2*T) → Option (X → S))
    (charge : D.R → X → ℝ),
    (∀ l y, Y l = some y → accept y) ∧
    (∀ r i, 0 ≤ charge r i) ∧
    (∀ r i row s, dec i r row = some s →
      (¬ ∃ l y, Y l = some y ∧ y i = s) →
      avg (fun j => ind (row j = f (ask i r j))) ≤ charge r i) ∧
    avg (fun r => avg (charge r)) ≤ 1/(T:ℝ)

variable {n A : ℕ} {P : Tight M T a} {D : Deck n A}

/-- A common proof length and alphabet, with independent local
    circuits and possibly repeated queries at each vertex. -/
abbrev Checks (P : Tight M T a) (D : Deck n A) := ∀ x, Local D T (P.checks x)

namespace Checks
variable (L : Checks P D)

abbrev Seed (P : Tight M T a) (D : Deck n A) := P.I × D.R

def access (e : M.E) (s : Seed P D) (j : D.J) : M.X × D.Z :=
  (M.game.left e,(L (M.game.left e)).ask (⟨e,rfl⟩,s.1) s.2 j)
abbrev Used := {z : M.X × D.Z // ∃ e s j, L.access e s j = z}

def decoder : M.game.Decoder (Seed P D) D.J D.S L.Used where
  q e s j := ⟨L.access e s j,e,s,j,rfl⟩
  onto := by
    rintro ⟨z,e,s,j,h⟩
    exact ⟨e,s,j,Subtype.ext h⟩
  sym e s row := ((L (M.game.left e)).dec (⟨e,rfl⟩,s.1) s.2 row).map Prod.fst

theorem query {x : M.X} (e : M.E) (he : M.game.left e = x) (i : P.I) (ρ : D.R)
    (j : D.J) :
    L.access e (i,ρ) j = (x,(L x).ask (⟨e,he⟩,i) ρ j) := by
  subst x
  rfl

theorem symbol {x : M.X} (e : M.E) (he : M.game.left e = x) (i : P.I) (ρ : D.R)
    (f : D.J → D.S) :
    L.decoder.sym e (i,ρ) f = ((L x).dec (⟨e,he⟩,i) ρ f).map Prod.fst := by
  subst x
  rfl

theorem perfect (cov : Covered M) (x : M.X) (w : M.E → M.S) (hw : P.toCompact.allowed x w) :
    ∃ f : L.Used → D.S, ∀ e, M.game.left e = x → ∀ s,
      L.decoder.sym e s (fun j => f (L.decoder.q e s j)) = some (w e) := by
  obtain ⟨y,ok,h⟩ := P.encode x (cov x) hw
  obtain ⟨f,read⟩ := (L x).perfect y ok
  refine ⟨fun z => f z.val.2,?_⟩
  rintro e he ⟨i,ρ⟩
  rw [L.symbol e he]
  change ((L x).dec _ ρ (fun j => f (L.access e (i,ρ) j).2)).map _ = _
  simp only [L.query e he,read]
  exact congrArg some (h (⟨e,he⟩,i))

def fill (f : L.Used → D.S) (x : M.X) (z : D.Z) : D.S :=
  if h : ∃ e s j, L.access e s j = (x,z) then f ⟨(x,z),h⟩ else Classical.arbitrary D.S

theorem filled (f : L.Used → D.S) {x : M.X} (e : M.E) (he : M.game.left e = x)
    (i : P.I) (ρ : D.R) (j : D.J) :
    L.fill f x ((L x).ask (⟨e,he⟩,i) ρ j) = f (L.decoder.q e (i,ρ) j) := by
  rw [fill,dif_pos (show ∃ u s k, L.access u s k = (x,_) from ⟨e,(i,ρ),j,L.query e he i ρ j⟩)]
  exact congrArg f (Subtype.ext (L.query e he i ρ j).symm)

#print axioms perfect
end Checks
end
end FlowShop.Game.Projection.Bundle.Apply
