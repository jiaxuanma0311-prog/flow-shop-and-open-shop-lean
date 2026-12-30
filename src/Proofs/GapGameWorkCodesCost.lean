import GapGameWorkCodesOrdinal
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option maxHeartbeats 900000
namespace RankCost
open Raw.Indexed

/-- Straight-line multiplication by two. -/
def two : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | d+1 => let x := two d; (x.1*2,x.2+1)

theorem two_ok (d : ℕ) : two d = (2^d,d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [two,ih,pow_succ]

/-- Each bit uses d multiplications for its threshold, one comparison,
    at most one subtraction and one list write. -/
def emit : ℕ → ℕ → List Bool × ℕ
  | 0, _ => ([],0)
  | d+1, i =>
    let h := two d
    if i < h.1 then
      let b := emit d i
      (false::b.1,h.2+3+b.2)
    else
      let b := emit d (i-h.1)
      (true::b.1,h.2+3+b.2)

theorem emit_ok (d i : ℕ) :
    (emit d i).1 = List.ofFn (word d i) ∧ (emit d i).2 ≤ d*(d+3) := by
  induction d generalizing i with
  | zero => simp [emit]
  | succ d ih =>
    have b : d+3+d*(d+3) ≤ (d+1)*(d+1+3) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
    simp only [emit,two_ok,word]
    split
    · refine ⟨?_,Nat.add_le_add_left (ih i).2 _ |>.trans b⟩
      simp [List.ofFn_succ,prepend,(ih i).1]
    · refine ⟨?_,Nat.add_le_add_left (ih (i-2^d)).2 _ |>.trans b⟩
      simp [List.ofFn_succ,prepend,(ih (i-2^d)).1]

/-- One pass over the ranks. Each row is additionally charged one
    write per bit to the array and two operations to store the row
    and accumulate its cost. This does not include deciding to which
    row an arbitrary symbol belongs. -/
def fill (m w : ℕ) : Array (Array Bool) × ℕ :=
  let rows := (List.finRange m).map fun i => emit w i.val
  ((rows.map fun y => y.1.toArray).toArray,(rows.map fun y => y.2+w+2).sum)

theorem fill_cost (m w : ℕ) : (fill m w).2 ≤ m*(w*(w+3)+w+2) := by
  let f (i : Fin m) := (emit w i.val).2 + w + 2
  have h := (Index.fin m).sum_bound f (m:=w*(w+3)+w+2) (fun i =>
    Nat.add_le_add_right (Nat.add_le_add_right (emit_ok w i.val).2 _) _)
  simpa only [fill,List.map_map,Function.comp_def,Index.fin,List.length_finRange,f] using h

theorem list_form {n : ℕ} (f : Fin n → Bool) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp

/-- The physical bit matrix depends only on the alphabet cardinality
    and width. The supplied numbering determines its row lookup. -/
theorem same {n A : ℕ} {S : Type} [Fintype S] (cap : Fintype.card S ≤ n^A)
    (order : S ≃ Fin (Fintype.card S)) :
    (fill (Fintype.card S) (degree n A+1)).1 = dictionary n A cap order := by
  simp only [fill,dictionary,Index.via,Index.load,Index.fin,List.map_map,Function.comp_def]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i _
  simp only [list_form,code,Function.Embedding.coeFn_mk,Equiv.apply_symm_apply,(emit_ok _ _).1]

theorem cubic {n A m : ℕ} (pos : 0 < m) (small : m ≤ n^A) :
    (fill m (degree n A+1)).2 ≤ 7*(n^A)^3 := by
  have h : 1 ≤ n^A := pos.trans_le small
  have b : degree n A+1 ≤ n^A :=
    Nat.lt_two_pow_self.trans_le (Nat.log2_self_le (show n^A ≠ 0 by omega))
  refine (fill_cost m _).trans ((Nat.mul_le_mul small
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul b
      (Nat.add_le_add_right b _)) b) _)).trans ?_)
  have t : n^A ≤ n^A * n^A := Nat.le_mul_of_pos_right _ h
  have v : 1 ≤ n^A * n^A := h.trans t
  have w : n^A*(n^A+3) + n^A + 2 ≤ 7*(n^A*n^A) := by rw [Nat.mul_add]; omega
  exact (Nat.mul_le_mul_left _ w).trans (le_of_eq (by ring))

#print axioms same
#print axioms cubic
end RankCost
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
