import JobShop.Route

namespace PaperLink.JobShop
open JS.Route

variable {J T : Type} {q D A g R m : ℕ} (X : System J T D A g q m) (j : J)

/-- A single radix accommodates the repetitions of every letter, including
the case R = 0, where only the exponent zero contributes any letters. -/
private theorem repetition_lt (u : Block D A g q R) :
    u.2.2.val < (R + 1)^q :=
  u.2.2.isLt.trans_le ((Nat.pow_le_pow_left (Nat.le_succ R) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos R) u.2.1.isLt.le))

private def blockNum (u : Block D A g q R) : ℕ :=
  (idx u.1 * q + (pos X j u).val) * (R + 1)^q + u.2.2.val

/-- A position within the route of job j, ordered by block, lap, and
then machine. Unused numbers between successive blocks are harmless. -/
def orderPos (u : Block D A g q R) (b : Bool) (i : Fin m) : ℕ :=
  (blockNum X j u * 2 + b.toNat) * m + i.val

variable (u v : Block D A g q R) (b d : Bool) (i l : Fin m)

private theorem blockNum_mono (h : before X j u v) :
    blockNum X j u < blockNum X j v := by
  unfold blockNum
  rw [pack_lt (repetition_lt u) (repetition_lt v),
    pack_lt (pos X j u).isLt (pos X j v).isLt]
  rcases h with h | ⟨he, hp | ⟨hc, hr⟩⟩
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨congrArg idx he, hp⟩)
  · exact .inr ⟨by unfold pos; rw [he, hc], hr⟩

private theorem blockNum_lt :
    blockNum X j u < blockNum X j v ↔ before X j u v := by
  refine ⟨fun h => ?_, blockNum_mono X j u v⟩
  rcases JS.Route.total X j u v with p | rfl | p
  · exact p
  · exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge h.le (blockNum_mono X j v u p)).elim

private theorem blockNum_eq :
    blockNum X j u = blockNum X j v ↔ u = v := by
  refine ⟨fun h => ?_, congrArg (blockNum X j)⟩
  rcases JS.Route.total X j u v with p | e | p
  · exact ((blockNum_mono X j u v p).ne h).elim
  · exact e
  · exact ((blockNum_mono X j v u p).ne h.symm).elim

private theorem pack_eq {a c i l n : ℕ} (hi : i < n) (hl : l < n) :
    a * n + i = c * n + l ↔ a = c ∧ i = l := by
  constructor
  · intro h
    have h1 := (pack hi hl).mp h.le
    have h2 := (pack hl hi).mp h.ge
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem orderPos_lt :
    orderPos X j u b i < orderPos X j v d l ↔
      before X j u v ∨ (u = v ∧ precedes b d i l) := by
  have bl : b.toNat < d.toNat ↔ b < d := by cases b <;> cases d <;> decide
  have be : b.toNat = d.toNat ↔ b = d := by cases b <;> cases d <;> decide
  unfold orderPos precedes
  rw [pack_lt i.isLt l.isLt, pack_lt b.toNat_lt d.toNat_lt,
    pack_eq b.toNat_lt d.toNat_lt, blockNum_lt, blockNum_eq, bl, be, Fin.lt_def]
  simp only [or_assoc, and_assoc, and_or_left]

theorem orderPos_inj :
    orderPos X j u b i = orderPos X j v d l → u = v ∧ b = d ∧ i = l := by
  have be : b.toNat = d.toNat ↔ b = d := by cases b <;> cases d <;> decide
  unfold orderPos
  rw [pack_eq i.isLt l.isLt, pack_eq b.toNat_lt d.toNat_lt, blockNum_eq, be,
    Fin.val_inj, and_assoc]
  exact id

end PaperLink.JobShop
