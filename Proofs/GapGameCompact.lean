import GapGameBudget

namespace FlowShop.Game.Projection.Bundle
open Classical
noncomputable section

/-- Enough room to list even a dense relation for AND, NOT, copying
    and all output pins. An arbitrary HasNet predicate can be much larger. -/
structure Compact (M : Bundle) (u b : ℕ) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  net : M.game.Presentation I J
  tape : Fintype.card I ≤ u^(9*b)
  index : Fintype.card J ≤ u^b
  degree : ∀ x, Fintype.card {e // M.game.left e = x} ≤ u^(9*b)
attribute [instance] Compact.fi Compact.fj

variable {M : Bundle} {u b h : ℕ} {r : M.Input u b h}

theorem Compact.ready (A : M.Compact u b) (hu : 1 ≤ u) : HasNet b M u := by
  refine ⟨{I := A.I, J := A.J, net := A.net, tape := A.tape.trans ?_, index := A.index.trans ?_}⟩
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right hu (by omega)
  · exact Nat.pow_le_pow_right hu (by omega)

/-- A list of the truth values of all five relations and all outputs
    has this many positions. An output is encoded by its incidence
    matrix, so no sorting, address compression or sparsity is needed. -/
def Compact.Slots (A : M.Compact u b) (x : M.X) :=
  (A.I × A.I × A.I) ⊕ (A.I × A.I) ⊕ (A.I × A.I) ⊕ A.I ⊕ A.I ⊕
    ({e // M.game.left e = x} × A.J × A.I)

instance (A : M.Compact u b) (x : M.X) : Fintype (A.Slots x) := by
  unfold Compact.Slots
  infer_instance

def Compact.entry (A : M.Compact u b) (x : M.X) : A.Slots x → Prop
  | .inl (i,j,k) => (A.net.net x).band i j k
  | .inr (.inl (i,j)) => (A.net.net x).bnot i j
  | .inr (.inr (.inl (i,j))) => (A.net.net x).copy i j
  | .inr (.inr (.inr (.inl i))) => (A.net.net x).one i ∨ i = A.net.o
  | .inr (.inr (.inr (.inr (.inl i)))) => (A.net.net x).zero i
  | .inr (.inr (.inr (.inr (.inr (e,j,i))))) => A.net.wires e j = i

theorem Compact.records (A : M.Compact u b) (x : M.X) (hu : 16 ≤ u) (hb : 1 ≤ b) :
    Fintype.card (A.Slots x) ≤ u^(28*b) := by
  have pos : 0 < u := by omega
  have h1 : Fintype.card A.I ≤ u^(27*b) :=
    A.tape.trans (Nat.pow_le_pow_right pos (by omega))
  have h2 : Fintype.card A.I * Fintype.card A.I ≤ u^(27*b) := by
    refine (Nat.mul_le_mul A.tape A.tape).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  have h3 : Fintype.card A.I * (Fintype.card A.I * Fintype.card A.I) ≤ u^(27*b) := by
    refine (Nat.mul_le_mul A.tape (Nat.mul_le_mul A.tape A.tape)).trans ?_
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  have h4 : Fintype.card {e // M.game.left e = x} * (Fintype.card A.J * Fintype.card A.I)
      ≤ u^(27*b) := by
    refine (Nat.mul_le_mul (A.degree x) (Nat.mul_le_mul A.index A.tape)).trans ?_
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  unfold Slots
  simp only [Fintype.card_sum,Fintype.card_prod]
  calc
    _ ≤ u^(27*b) * 6 := by omega
    _ ≤ u^(27*b) * u := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [←pow_succ]; exact Nat.pow_le_pow_right pos (by omega)

def SmallCheck.compact (B : SmallCheck r) (hu : 16 ≤ u) (hb : 225 ≤ b)
    (hl : M.game.LocalSizes (u^8) b) : (r.next hu).Compact u b where
  I := Rows.Tape u (Check.Cell r B.I) B.C
  J := ZMod r.q
  net := (B.localCheck.row hu).presentation (addresses hl).some
  tape := (B.all_cells hu).trans (Nat.pow_le_pow_right (by omega) (by omega))
  index := by
    rw [ZMod.card]
    exact (field hu r).trans (Nat.pow_le_pow_right (by omega) (by omega))
  degree x := by
    letI : Nonempty (Port u) := ⟨⟨0,by positivity⟩⟩
    have ports : Fintype.card (Port u) ≤ u^17 := by
      rw [Fintype.card_fin,←pow_mul,show 17=1+16 by rfl,pow_add,pow_one]
      exact Nat.mul_le_mul_right _ (by omega)
    have num : Fintype.card (ZMod r.q) ≤ u^9 := by rw [ZMod.card]; exact field hu r
    refine le_trans (le_trans card_irrel.le
      (M.game.new_left_degree r.D r.step (r.coding hu).code r.perm x)) ?_
    refine le_trans (Nat.mul_le_mul ports (Nat.mul_le_mul num
      (Nat.mul_le_mul r.queries (hl.2 x.2)))) ?_
    rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)

def SmallInputs (b : ℕ) (M : Bundle) (u : ℕ) := Nonempty (M.Compact u b)

def OnCompact (b h : ℕ) := ∀ (M : Bundle) (u : ℕ), 16 ≤ u →
  M.Compact (u^8) b → M.game.LocalSizes (u^8) b →
  ∃ r : M.Input u b h, Nonempty (SmallCheck r)

theorem compact_steps (hb : 225 ≤ b) (checker : OnCompact b h) :
    LocalConstruction (SmallInputs b) b h := by
  rintro M u hu ⟨A⟩ hl
  obtain ⟨r,⟨B⟩⟩ := checker M u hu A hl
  exact ⟨r,⟨B.compact hu hb hl⟩⟩

#print axioms compact_steps
#print axioms Compact.records
end
end FlowShop.Game.Projection.Bundle
