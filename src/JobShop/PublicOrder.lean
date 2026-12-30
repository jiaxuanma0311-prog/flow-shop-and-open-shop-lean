import JobShop.Reduction

/-! Every job's permutation-ordered blocks have a consecutive public
    numbering. Both laps use the ordinary order of the machines. -/

namespace JS.Public
noncomputable section
open JS.Route JS.BoolSys

section Blocks
variable {J T : Type} {D A g q R m : ℕ}
variable (X : System J T D A g q m) (j : J) (u v : Block D A g q R)

/-- Mixed-radix sort key. The extra one allows the empty/zero-base cases. -/
def key : ℕ :=
  (idx u.1 * q + (pos X j u).val) * (R+1)^q + u.2.2.val

theorem key_digit (u : Block D A g q R) : u.2.2.val < (R+1)^q :=
  u.2.2.isLt.trans_le ((Nat.pow_le_pow_left (Nat.le_succ R) _).trans
    (pow_le_pow_right₀ (by omega) u.2.1.isLt.le))

theorem key_strict (h : before X j u v) : key X j u < key X j v := by
  apply (pack_lt (key_digit u) (key_digit v)).mpr
  rcases h with h | ⟨e,h|⟨c,h⟩⟩
  · exact .inl ((pack_lt (pos X j u).isLt (pos X j v).isLt).mpr (.inl h))
  · exact .inl ((pack_lt (pos X j u).isLt (pos X j v).isLt).mpr (.inr ⟨congrArg idx e,h⟩))
  · right
    exact ⟨by unfold pos; rw [e,c],h⟩

theorem key_inj : Function.Injective (key (R := R) X j) := by
  intro u v h
  rcases total X j u v with h' | h' | h'
  · exact ((key_strict X j u v h').ne h).elim
  · exact h'
  · exact ((key_strict X j v u h').ne h.symm).elim

theorem key_lt : key X j u < key X j v ↔ before X j u v := by
  refine ⟨fun h => ?_,key_strict X j u v⟩
  rcases total X j u v with h' | h' | h'
  · exact h'
  · subst v
    exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge (key_strict X j v u h').le h).elim

def orderBlocks : Fin (Fintype.card (Block D A g q R)) ≃ Block D A g q R :=
  letI := LinearOrder.lift' _ (key_inj (R := R) X j)
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

theorem orderBlocks_lt (a b : Fin (Fintype.card (Block D A g q R))) :
    before X j (orderBlocks X j a) (orderBlocks X j b) ↔ a < b := by
  letI := LinearOrder.lift' _ (key_inj (R := R) X j)
  rw [← key_lt]
  exact (Fintype.orderIsoFinOfCardEq (Block D A g q R) rfl).lt_iff_lt

theorem orderBlocks_symm_lt :
    (orderBlocks X j).symm u < (orderBlocks X j).symm v ↔ before X j u v := by
  rw [← orderBlocks_lt X j, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Blocks

def orderJobs (m g : ℕ) [NeZero g] : Fin (m*g) ≃ Job m g :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv g).toEquiv)

/-- One row per job, with k two-lap blocks. The only entries are durations. -/
structure Flat (m : ℕ) where
  n : ℕ
  k : ℕ
  time : Fin n → Fin k → Bool → Fin m → ℕ

abbrev Op (k m : ℕ) := Fin k × Bool × Fin m

section Sequence
variable {k m : ℕ}

def boolFin : Bool ≃ Fin 2 :=
  Equiv.ofBijective (fun b => (⟨b.toNat,b.toNat_lt⟩ : Fin 2))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp⟩
      intro b d h
      have hs := congrArg Fin.val h
      cases b <;> cases d <;> simp_all)

def serialIso (k m : ℕ) : Op k m ≃ Fin (k*2*m) :=
  (Equiv.prodAssoc (Fin k) Bool (Fin m)).symm.trans
    ((Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl _) boolFin).trans finProdFinEquiv)
      (Equiv.refl _)).trans finProdFinEquiv)

def serial (o : Op k m) := (serialIso k m o).val

theorem serial_formula (a : Fin k) (b : Bool) (i : Fin m) :
    serial (a,b,i) = (a.val*2 + b.toNat)*m + i.val := by
  change i.val + m*(b.toNat + 2*a.val) = _
  ring

theorem serial_lt (a c : Fin k) (b d : Bool) (i l : Fin m) :
    serial (a,b,i) < serial (c,d,l) ↔ a < c ∨ (a = c ∧ precedes b d i l) := by
  rw [serial_formula,serial_formula,pack_lt i.isLt l.isLt,pack_lt b.toNat_lt d.toNat_lt]
  have h1 : (b.toNat < d.toNat) ↔ b < d := by cases b <;> cases d <;> decide
  have h2 : a.val * 2 + b.toNat = c.val * 2 + d.toNat ↔ a = c ∧ b = d := by
    have hb : b.toNat = d.toNat ↔ b = d := by cases b <;> cases d <;> decide
    rw [← hb, Fin.ext_iff]
    have hbt := b.toNat_lt
    have hdt := d.toNat_lt
    omega
  rw [h1, h2, ← Fin.ext_iff]
  change (a < c ∨ a = c ∧ b < d) ∨ (a = c ∧ b = d) ∧ i < l ↔ _
  unfold precedes
  tauto

theorem serial_pred (v : Op k m) (h : 0 < serial v) :
    ∃ w : Op k m, serial w + 1 = serial v := by
  have ht : serial v < k*2*m := (serialIso k m v).isLt
  let i : Fin (k*2*m) := ⟨serial v - 1, by omega⟩
  refine ⟨(serialIso k m).symm i, ?_⟩
  change (serialIso k m ((serialIso k m).symm i)).val + 1 = _
  rw [Equiv.apply_symm_apply]
  exact Nat.sub_add_cancel h

end Sequence
end
end JS.Public

