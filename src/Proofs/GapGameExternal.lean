import GapGameLocalDecode
namespace FlowShop.Game.Projection.Bundle
open Classical
noncomputable section
variable {M : Bundle} {u b h : ℕ}

/-- One-scale external data expressed against the actual relation on
    local Boolean words. No game completeness, soundness, transformed
    verifier, iterated instance or SAT compiler is supplied. -/
structure LocalData (P : M.Compact (u^8) b) (h : ℕ) where
  R : Type
  J : Type
  A : Type
  Z : Type
  [fr : Fintype R]
  [fj : Fintype J]
  [fa : Fintype A]
  [fz : Fintype Z]
  [nr : Nonempty R]
  [nj : Nonempty J]
  [na : Nonempty A]
  D : M.game.Decoder R J A Z
  owner : Z → M.X
  locality : ∀ e r j, owner (D.q e r j) = M.game.left e
  perfect : ∀ x w, P.allowed x w → ∃ f : Z → A,
    ∀ e, M.game.left e = x → ∀ r, D.sym e r (fun j => f (D.q e r j)) = some (w e)
  lists : P.localList D (u^8)
  step : ∀ y, D.compose.Incoming y → Port u → D.compose.Incoming y
  perm : ∀ y r, Function.Injective (fun i => step y i r)
  gap : ∀ y (f : D.compose.Incoming y → ℝ), avg f = 0 →
      avg (fun i => avg (fun r => f (step y i r)) ^ 2) ≤
        1 / ((u:ℝ)^8)^2 * avg (fun i => f i ^2)
  d : ℕ
  ds : d + 4 ≤ u ^ 4
  size : Fintype.card A ≤ (u^8)^(d+1)
  queries : Fintype.card J ≤ (u^8)^b
  seeds : Fintype.card R ≤ u^h
  q : ℕ
  [prime : Fact q.Prime]
  pr : u^8 ≤ q
  limit : q < 2*u^8
  digits : A ↪ (Fin (d+1) → ZMod q)

attribute [instance] LocalData.fr LocalData.fj LocalData.fa LocalData.fz LocalData.nr
  LocalData.nj LocalData.na LocalData.prime

def LocalData.input {P : M.Compact (u^8) b} (L : LocalData P h) : M.Input u b h where
  R := L.R
  J := L.J
  A := L.A
  Z := L.Z
  D := L.D
  good := P.glue L.D L.owner L.locality L.perfect
  dec := P.transfer L.D L.lists
  step := L.step
  perm := L.perm
  gap := L.gap
  d := L.d
  ds := L.ds
  size := L.size
  queries := L.queries
  seeds := L.seeds
  q := L.q
  pr := L.pr
  limit := L.limit
  digits := L.digits

def LocalChecks (b h : ℕ) := ∀ (M : Bundle) (u : ℕ), 16 ≤ u →
  ∀ P : M.Compact (u^8) b, M.game.LocalSizes (u^8) b →
  ∃ L : LocalData P h, Nonempty (SingleBinary L.input)

theorem local_checks (hb : 225 ≤ b) (source : LocalChecks b h) : OnCompact b h := by
  apply binary_checks hb
  intro M u hu P sizes
  obtain ⟨L,checks⟩ := source M u hu P sizes
  exact ⟨L.input,checks⟩

end
end FlowShop.Game.Projection.Bundle

namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.Game.Projection Traversal
noncomputable section

def Sources.from_local {a h z : ℕ} {B H : ℝ} (ha : 225 ≤ a)
    (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (decoder : Bundle.LocalChecks a h) (ds : ∀ M : Bundle, M.game.RepetitionAt z)
    (graphs : GraphTheorem) (start : ℕ) (bounds : ∀ i, start ≤ i+2 → LocalBounds i B H) :
    Sources a h z B H :=
  Sources.from_checks ha ex hz (Bundle.local_checks ha decoder) ds graphs start bounds

#print axioms Sources.from_local
end
end SharpFlow.Advice.Eliminate
