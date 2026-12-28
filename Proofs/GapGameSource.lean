import GapGameCompact
import JointUniform

namespace SharpFlow.Advice.Eliminate
open Classical FlowShop FlowShop.Game.Projection Traversal
noncomputable section
variable {a h z : ℕ} {B H : ℝ}

theorem QueryGates.small (ha : 225 ≤ a)
    (F : Formula) (x v : Bits) (k l : ℕ) (len : (F.input x v k).length ≤ l) :
    Bundle.SmallInputs a (Bundle.base (predicate F x v k)) l := by
  have count := (bit_count F x v k).trans len
  have pos : 0 < Fintype.card (Index F k) := Fintype.card_pos
  have lim : l ≤ l^(9*a) := Nat.le_self_pow (by omega) _
  refine ⟨{I := Index F k, J := Unit, net := presentation F x v k,
           tape := count.trans lim, index := ?_, degree := ?_}⟩
  · rw [Fintype.card_unit]
    exact Nat.pow_pos (by omega)
  · intro y
    refine le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ?_
    change Fintype.card (Fin (k+1)) ≤ _
    refine le_trans ?_ (count.trans lim)
    simp only [Index,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    omega

/-- At each scale the only circuit still requested of the decoder
    is for a single old query. The compiler handles coding, regular
    ports, all incoming rows and the initial formula itself. -/
def Sources.from_checks (ha : 225 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (checks : Bundle.OnCompact a h) (ds : ∀ M : Bundle, M.game.RepetitionAt z)
    (graphs : GraphTheorem) (start : ℕ) (bounds : ∀ i, start ≤ i+2 → LocalBounds i B H) :
    Sources a h z B H where
  ha := by omega
  ex := ex
  hz := hz
  Inv := Bundle.SmallInputs a
  init := QueryGates.small ha
  step := Bundle.compact_steps ha checks
  finish := by
    rintro p hp _ M u ⟨A⟩ loc
    have pos : 1 ≤ u := by
      by_contra! small
      have impossible := A.tape
      have : u = 0 := by omega
      subst u
      rw [zero_pow (by omega)] at impossible
      have : 0 < Fintype.card A.I := Fintype.card_pos_iff.mpr ⟨A.net.o⟩
      omega
    exact Bundle.finish_net _ _ (A.ready pos) loc
  ds := ds
  graphs := graphs
  start := start
  localBounds := bounds

#print axioms Sources.from_checks
end
end SharpFlow.Advice.Eliminate
