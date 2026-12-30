import GapGameWorkCodesOrder
import GapGameWorkBuildSource

namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4500
variable {n T A C k a : ℕ} {M : Bundle} {S : Type} [Fintype S] [Nonempty S]

/-- Both local alphabets are encoded by exactly their explicit indices.
    The decoder need only supply the finite proof alphabet and its order. -/
theorem proof_numbered {D : Decoder n T A C k S} (q : Physical D) :
    Raw.Indexed.Ordered D.number q.key.words ∧
    Raw.Codes q.key.words (Raw.Indexed.last n A D.D.S) :=
  ⟨Raw.Indexed.ordered D.D.alphabet D.number,Raw.Indexed.valid D.D.alphabet D.number⟩

theorem query_numbered (s : Source M T a)
    {D : Decoder (length T a) T A C k (M.S × Bool)} (p : Physical D) :
    letI := s.eqS
    Raw.Indexed.Ordered (number (s.letters.prod Index.bool)) (s.prepare p).bits ∧
    Raw.Codes (s.prepare p).bits (Raw.Indexed.last (Fintype.card (Alphabet M)) 1 (Alphabet M)) := by
  letI := s.eqS
  let ord := number (s.letters.prod Index.bool)
  have h : Fintype.card (Alphabet M) ≤ Fintype.card (Alphabet M)^1 := by simp
  exact ⟨Raw.Indexed.ordered h ord,Raw.Indexed.valid h ord⟩

def dictionary (n A : ℕ) (cap : Fintype.card S ≤ n^A)
    (order : S ≃ Fin (Fintype.card S)) : Array (Array Bool) :=
  let symbols := (Index.fin (Fintype.card S)).via order.symm
  symbols.load (fun x => (Index.fin (degree n A+1)).load (Raw.Indexed.code n A cap order x))

omit [Nonempty S] in
theorem accessible [DecidableEq S] (cap : Fintype.card S ≤ n^A)
    (order : S ≃ Fin (Fintype.card S)) (s : S) (i : Fin (degree n A+1)) :
    let symbols := (Index.fin (Fintype.card S)).via order.symm
    (symbols.read (dictionary n A cap order) s).bind
      (fun v => (Index.fin (degree n A+1)).read v i) =
        some (Raw.Indexed.word (degree n A+1) (order s).val i) := by
  simp only [dictionary,Index.reads,Option.some_bind]
  rfl

theorem stored_size (cap : Fintype.card S ≤ n^A)
    (order : S ≃ Fin (Fintype.card S)) :
    (dictionary n A cap order).size = Fintype.card S ∧
    (∀ row ∈ (dictionary n A cap order).toList, row.size = degree n A+1) ∧
    (dictionary n A cap order).size * (degree n A+1) ≤ (n^A)^2 := by
  have eq : (dictionary n A cap order).size = Fintype.card S := by
    simp only [dictionary,Index.load,List.size_toArray,List.length_map,Index.size]
  refine ⟨eq,?_,?_⟩
  · intro row h
    simp only [dictionary,Index.load,List.toList_toArray,List.mem_map] at h
    obtain ⟨x,_,rfl⟩ := h
    simp only [List.size_toArray,List.length_map,Index.size,Fintype.card_fin]
  · rw [eq,sq]
    have pos : 0 < n^A := Fintype.card_pos.trans_le cap
    exact Nat.mul_le_mul cap (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le pos.ne'))

example : List.ofFn (Raw.Indexed.word 4 5) = [false,true,false,true] := rfl

#print axioms proof_numbered
#print axioms query_numbered
#print axioms accessible
#print axioms stored_size
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
