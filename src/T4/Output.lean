import T4.EnumCost
import T4.PadEmit
import T4.Query

/-! A single reduction from the original signed input. The two clause tags
and the extra variables are generated on demand by transform; fetch_spec
bounds the branch and input-read cost included in the scans. The emitter
receives the three already generated lists, so Fintype is needed only for
proofs of their lengths and of the matrix represented by the output. -/

namespace FinalT4

private def reuseList {A : Type} [Catalog A] (l : List A)
    (h : l = Catalog.ls) : Catalog A where
  ls := l
  nodup := by rw [h]; exact Catalog.nodup
  mem := by rw [h]; exact Catalog.mem

private theorem reuseList_eq {A : Type} [i : Catalog A] (l : List A)
    (h : l = Catalog.ls) : reuseList l h = i := by
  subst l
  rfl

section Generic
variable {C V : Type} [Catalog C] [Catalog V] [DecidableEq C] [DecidableEq V]
  (g : Formula C V)

def writeFormula : List (List Nat) × Nat :=
  let ms := runM g
  let js := runJ g
  let vs := ms.1.map Sum.inl ++ js.1.map Sum.inr
  let os := vs ×ˢ List.finRange 3
  let t := ms.2 + js.2 + 32*vs.length + 20
  let w := @emitPad (M g) (J g)
    (reuseList ms.1 (runM_eq g))
    (reuseList js.1 (runJ_eq g))
    (reuseList os (runOrder_eq g)) _ _ (query g)
  (w.1, t + w.2 + 10)

theorem writeFormula_spec :
    writeFormula g =
      ((emitPad (query g)).1,(runOrder g).2+(emitPad (query g)).2+10) := by
  have ho := reuseList_eq _ (runOrder_eq g)
  dsimp only [runOrder] at ho
  dsimp only [writeFormula,runOrder]
  rw [reuseList_eq _ (runM_eq g),reuseList_eq _ (runJ_eq g),ho]

end Generic

variable {n m : Nat} (f : Formula (Fin n) (Fin m))

abbrev Index := PadIndex (M (transform f)) (J (transform f))

def output : Index f → Index f → Nat := pad (raw (transform f))

def compileSAT : List (List Nat) × Nat := writeFormula (transform f)

theorem compile_eq : (compileSAT f).1 = dense (output f) := by
  rw [compileSAT,writeFormula_spec]
  exact emitPad_correct _ _ (query_eq (transform f))

theorem dimension : Fintype.card (Index f) = 9*m+951*n+9 := by
  unfold Index
  rw [pad_card,m_card,j_card]
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_option,Fintype.card_bool,
    Fintype.card_fin]
  omega

theorem dimension_used (h : Used f) : Fintype.card (Index f) ≤ 978*n+9 := by
  have hv := used_bound h
  simp only [Fintype.card_fin] at hv
  rw [dimension]
  omega

private theorem quartic_bound (m n : Nat) :
    30000*(n*2+1)*(m+(n+1)+1) + (9*m+951*n+9+1)^3*(1000*(n*2+1)+64)+10 ≤
      10^14 * (m+n+1)^4 := by
  let z := m+n+1
  have hz : 0 < z := by unfold z; omega
  have d : 9*m+951*n+9+1 ≤ 1000*z := by unfold z; omega
  have a : 1000*(n*2+1)+64 ≤ 3000*z := by unfold z; omega
  have b : 30000*(n*2+1) ≤ 60000*z := by unfold z; omega
  have c : m+(n+1)+1 ≤ 2*z := by unfold z; omega
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left d 3) a
  rw [Nat.mul_pow,Nat.mul_mul_mul_comm,← Nat.pow_succ] at h₁
  change _ ≤ 1000^3*3000*z^4 at h₁
  have h₂ := Nat.mul_le_mul b c
  rw [Nat.mul_mul_mul_comm,← Nat.pow_two] at h₂
  have h₃ : z^2 ≤ z^4 := Nat.pow_le_pow_right hz (by decide)
  have h₄ : 0 < z^4 := Nat.pow_pos hz
  change _ ≤ 10^14*z^4
  omega

theorem compile_cost : (compileSAT f).2 ≤ 10^14 * (m+n+1)^4 := by
  have ho := runOrder_cost (transform f)
  have he := emitPad_cost _ (query_cost (transform f))
  rw [show Fintype.card (PadIndex (M (transform f)) (J (transform f))) =
    9*m+951*n+9 from dimension f] at he
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin] at ho he
  rw [compileSAT,writeFormula_spec]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add ho he) 10) (quartic_bound m n)

end FinalT4
