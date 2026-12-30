import GapGameClosingMain
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section

/-- An actual alphabet bound is necessary. A bound on the length of
    a binary embedding alone would not suffice. -/
structure Tight (M : Bundle) (T a : ℕ) extends M.Compact T a where
  symbols : Fintype.card M.S ≤ T^9
  pins : Fintype.card J ≤ T^9

variable {M : Bundle} {u T a h : ℕ}

theorem start (ha : 225 ≤ a) (F : SharpFlow.Advice.Eliminate.Formula)
    (x v : SharpFlow.Advice.Bits) (k : ℕ) (hu : 2 ≤ T) (len : (F.input x v k).length ≤ T) :
    Nonempty (Tight (base (SharpFlow.Advice.Eliminate.predicate F x v k)) T a) := by
  have size := (SharpFlow.Advice.Eliminate.QueryGates.bit_count F x v k).trans len
  have lim : T ≤ T^(9*a) := Nat.le_self_pow (by omega) _
  have big : 2 ≤ T^9 := hu.trans (Nat.le_self_pow (by decide) _)
  refine ⟨{ I := SharpFlow.Advice.Eliminate.QueryGates.Index F k,
            J := Unit, net := SharpFlow.Advice.Eliminate.QueryGates.presentation F x v k,
            tape := size.trans lim, index := ?_, degree := ?_, symbols := ?_, pins := ?_ }⟩
  · rw [Fintype.card_unit]
    exact Nat.pow_pos (by omega)
  · intro y
    refine le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ?_
    change Fintype.card (Fin (k+1)) ≤ _
    refine le_trans ?_ (size.trans lim)
    simp only [SharpFlow.Advice.Eliminate.QueryGates.Index,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_bool]
    omega
  · change Fintype.card Bool ≤ _
    rwa [Fintype.card_bool]
  · rw [Fintype.card_unit]; omega

def again {r : M.Input u a h} (B : SmallCheck r) (hu : 16 ≤ u) (ha : 225 ≤ a)
    (hl : M.game.LocalSizes (u^8) a) : Tight (r.next hu) u a where
  toCompact := B.compact hu ha hl
  symbols := by
    change Fintype.card (ZMod r.q) ≤ _
    rw [ZMod.card]
    exact SmallCheck.field hu r
  pins := by
    change Fintype.card (ZMod r.q) ≤ _
    rw [ZMod.card]
    exact SmallCheck.field hu r

namespace Tight
variable (P : Tight M T a) (x : M.X)

/-- Repeat every old coordinate once per transcript position. The
    extra bit stores a local witness. Thus the external decoder sees
    an ordinary deterministic predicate, not existential semantics. -/
abbrev Old (M : Bundle) (x : M.X) := {e : M.E // M.game.left e = x}
abbrev Position := Old M x × P.I
abbrev Word := P.Position x → M.S × Bool

def underlying (w : P.Word x) (e : M.E) : M.S :=
  if he : M.game.left e = x then (w (⟨e,he⟩,P.net.o)).1 else Classical.arbitrary M.S

def witness (w : P.Word x) (i : P.I) : Bool :=
  if h : Nonempty (Old M x) then (w (h.some,i)).2 else false

def checks (w : P.Word x) :=
  (∀ p : P.Position x, (w p).1 = P.underlying x w p.1) ∧
  (∀ t, P.toCompact.entry x t → P.toCompact.holds x
      (P.underlying x w) (P.witness x w) t)

theorem decode {w : P.Word x} (hw : P.checks x w) :
    P.toCompact.allowed x (P.underlying x w) ∧
    ∀ p : P.Position x, P.underlying x w p.1 = (w p).1 :=
  ⟨(P.toCompact.records_exact x _).mpr ⟨_,hw.2⟩, fun p => (hw.1 p).symm⟩

theorem encode (hx : Nonempty (Old M x)) {w : M.E → M.S}
    (hw : P.toCompact.allowed x w) :
    ∃ y : P.Word x, P.checks x y ∧ ∀ p : P.Position x, (y p).1 = w p.1 := by
  obtain ⟨v,accept,h⟩ := hw
  let y : P.Word x := fun p => (w p.1, v p.2)
  have bit : P.witness x y = v := by funext i; rw [witness,dif_pos hx]
  have eq (e : M.E) (he : M.game.left e = x) : P.underlying x y e = w e := by
    rw [underlying,dif_pos he]
  refine ⟨y,⟨fun p => (eq _ p.1.property).symm,?_⟩,fun _ => rfl⟩
  rw [bit]
  rintro (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩)
  · exact accept.band _ _ _
  · exact accept.bnot _ _
  · exact accept.copy _ _
  · exact fun p => Or.elim p (accept.one _) (fun ep => ep.symm ▸ accept.ok)
  · exact accept.zero _
  · intro hi
    change P.net.wires e j = i at hi
    subst i
    change v _ = P.net.bits (P.underlying x y e) j
    rw [eq e e.property]
    exact congrFun (h _ e.property) j

include P in
theorem alphabet (ht : 2 ≤ T) : Fintype.card (M.S × Bool) ≤ T^10 := by
  rw [Fintype.card_prod,Fintype.card_bool,pow_succ]
  exact Nat.mul_le_mul P.symbols ht

theorem coords (ht : 2 ≤ T) : Fintype.card (P.Position x) ≤ T^(18*a) := by
  unfold Position
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul (P.degree x) P.tape).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms encode
#print axioms decode
end Tight
end
end FlowShop.Game.Projection.Bundle.Apply
