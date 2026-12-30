import GapGameWorkExpenseRead
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
open RankCost
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4500
variable {M : Bundle} {T a A C k : ℕ} (s : Source M T a)
    (D : Decoder (length T a) T A C k (Alphabet M))

abbrev In (M : Bundle) := Alphabet M × Field M
abbrev Out {n : ℕ} {S : Type} [Fintype S] [Nonempty S]
    (E : Decoder n T A C k S) := Fin (Fintype.card E.D.S) × Fin (degree n A+1)

structure Requests {n : ℕ} (M : Bundle) (E : Decoder n T A C k (Alphabet M)) where
  query : List (In M)
  proof : List (Out E)

def requests (r : Requests M D) := r.query.length + r.proof.length

structure Paid where
  query : Array Bool
  proof : Array Bool
  generate : ℕ
  service : ℕ

def Paid.cost (e : Paid) : ℕ := e.generate + e.service
abbrev rows (s : Source M T a) := s.letters.prod Index.bool
abbrev marked (M : Bundle) := Fintype.card (Alphabet M)
abbrev columns (M : Bundle) := Batch.scaleWidth M+1
def pull (t : Array (Array Bool)) (req : In M) :=
  letI := s.eqS
  fetch (rows s) t req.1 req.2.val

/-- Materialize each matrix once. The two maps take any finite
    sequences, including repetitions. A proof symbol comes numbered.
    The service charge includes a write and a counter update. -/
def pay (r : Requests M D) : Paid :=
  let L := fill (marked M) (columns M)
  let R := fill (Fintype.card D.D.S) (degree (length T a) A+1)
  let queried := r.query.map (pull s L.1)
  let bits := r.proof.map fun z => probe R.1 z.1.val z.2.val
  ⟨(queried.map Prod.fst).toArray,bits.toArray,L.2+R.2,
    (queried.map (fun z => z.2+2)).sum + 6*r.proof.length⟩

theorem pulls (q : Physical D) (z : In M) :
    let result := pull s (fill (marked M) (columns M)).1 z
    result.1 = (s.prepare q).bits z.1 z.2 ∧ result.2 ≤ 4 * marked M + 5 := by
  letI := s.eqS
  exact fetch_ok (rows s) z.1 z.2

theorem answers (q : Physical D) (r : Requests M D) :
    (pay s D r).query = (r.query.map (fun z => (s.prepare q).bits z.1 z.2)).toArray ∧
    (pay s D r).proof =
      (r.proof.map (fun z => q.key.words (D.number.symm z.1) z.2)).toArray := by
  constructor
  · simp only [pay,List.map_map,Function.comp_def]
    apply congrArg List.toArray
    exact List.map_congr_left fun z _ => (pulls s D q z).1
  · apply congrArg List.toArray
    apply List.map_congr_left
    intro z _
    rw [probe_ok]
    change _ = Raw.Indexed.word _ (D.number (D.number.symm z.1)).val z.2
    rw [D.number.apply_symm_apply]

variable (q : Physical D)
include q in
theorem paid (r : Requests M D) :
    (pay s D r).cost ≤ 7 * (marked M)^3 + 7*((length T a)^A)^3 +
      (4*marked M+7)*requests D r := by
  have genL : (fill (marked M) (columns M)).2 ≤ 7*(marked M)^3 := by
    simpa only [pow_one] using (cubic (n:=marked M) (A:=1) (m:=marked M)
      Fintype.card_pos (by simp))
  have genR := cubic Fintype.card_pos D.D.alphabet
  have loc := fun z => (pulls s D q z).2
  let u := r.query.map (pull s (fill (marked M) (columns M)).1)
  have cut : (u.map (fun z => z.2+2)).sum ≤ (4*marked M+7)*r.query.length := by
    have h := (u.map (fun z => z.2+2)).sum_le_card_nsmul (4*marked M+7) (by
      intro n hn
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
      exact Nat.add_le_add_right (loc x) 2)
    rw [smul_eq_mul,List.length_map,show u.length = r.query.length from List.length_map _,
      Nat.mul_comm] at h
    exact h
  rw [requests,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add genL genR)
    (Nat.add_le_add cut (Nat.mul_le_mul_right _ (by omega)))

#print axioms answers
#print axioms paid
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
