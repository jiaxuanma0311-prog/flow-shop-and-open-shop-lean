import JobShop.AssignRows

/-! The work count here charges a prefix comparison against one row
or a check of a pair of slots as one test. It is not a bit-operation count.
The enumeration scans all lists and retains the first passing list. -/
namespace JS.Assign
open Finset
open scoped Classical
noncomputable section

variable {R B J : Type} [Fintype R] [Fintype B] [Fintype J] {d D m M : ℕ}
variable (read : R → Finset B)

/-- Count every scan of a row in 'finiteBalance' and every ordered pair
in 'Separated', without short-circuiting either predicate. -/
def trialTests (q : List (R ⊕ B)) (f : R ⊕ B → Word J d) : ℕ :=
  q.length^2 + ∑ r : R, ((letters (uses read) q f r).length + 1) * Fintype.card R

theorem slot_count (size : Fintype.card R ≤ 27*M) (width : ∀ r, (read r).card ≤ 5)
    (cover : ∀ b, ∃ r, b ∈ read r) :
    (slots R B).length ≤ 162*M := by
  have hB : Fintype.card B ≤ Fintype.card R * 5 := by
    have eq : (univ : Finset R).biUnion read = univ := by
      ext b; simp [cover b]
    simpa [eq] using card_biUnion_le_card_mul univ read 5 (fun r _ => width r)
  simp only [slots,List.length_append,List.length_map,length_toList,card_univ]
  omega

omit [Fintype J] in
theorem test_bound (size : Fintype.card R ≤ 27*M) (width : ∀ r, (read r).card ≤ 5)
    (cover : ∀ b, ∃ r, b ∈ read r) (q : List (R ⊕ B)) (hq : q <+: slots R B)
    (f : R ⊕ B → Word J d) :
    trialTests read q f ≤ 31347 * M^2 := by
  have sq := Nat.pow_le_pow_left (hq.length_le.trans (slot_count read size width cover)) 2
  have hr (r : R) : ((letters (uses read) q f r).length + 1) * Fintype.card R ≤ 7*(27*M) := by
    have len := (hq.sublist.filter (fun x => decide (uses read r x))).length_le
    rw [order_slots,List.length_cons,List.length_map,order_length] at len
    apply Nat.mul_le_mul _ size
    rw [letters,List.length_map]
    have := width r
    omega
  have tot := sum_le_sum (s := univ) (fun r _ => hr r)
  rw [sum_const,smul_eq_mul,card_univ] at tot
  exact (Nat.add_le_add sq (tot.trans (Nat.mul_le_mul_right _ size))).trans (le_of_eq (by ring))

/-- This indexes exactly the candidate states inspected by 'advance':
at slot i the prefix already assigned is 'take i' and the trial
replaces slot i with w. -/
def allTests (M D : ℕ) (relR : R → R → Prop) (relB : B → B → Prop)
    (P : Fin m → J → Equiv.Perm J) (start : R ⊕ B → Word J d) : ℕ :=
  let q := slots R B
  let good := Separated (viewers read P) (related relR relB)
  ∑ i : Fin q.length, ∑ w : Word J d,
    trialTests read (q.take (i.val+1)) (Function.update
      (runLists M D (uses read) good start (q.take i.val)).f (q.get i) w)

theorem allTests_bound (relR : R → R → Prop) (relB : B → B → Prop)
    (P : Fin m → J → Equiv.Perm J) (start : R ⊕ B → Word J d)
    (hd : 0 < D) (hm : 2 * D * (Fintype.card J ^ d) ^ 6 ≤ M)
    (size : Fintype.card R ≤ 27*M) (width : ∀ r, (read r).card ≤ 5)
    (cover : ∀ b, ∃ r, b ∈ read r) :
    allTests read M D relR relB P start ≤ 5078214 * M^4 := by
  have hT := trials_per_copy read relR relB P start hd hm size width cover
  unfold runCopy at hT
  rw [(trial_count _ _ _ _ _ _).2] at hT
  let q := slots R B
  apply le_trans (b := ∑ _i : Fin q.length, ∑ _w : Word J d, 31347 * M^2)
  · unfold allTests
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro w _
    exact test_bound read size width cover _ (List.take_prefix _ _) _
  · simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hT).trans (le_of_eq (by ring))

omit [Fintype J] [Fintype B] in
/-- For any pair of slots, even a direct Cartesian product implementation
of disjointness needs only a constant number of job-index comparisons. -/
theorem disjointWork (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (P : Fin m → J → Equiv.Perm J) (f : R ⊕ B → Word J d) (x y : R ⊕ B) :
    ((audience read P f x) ×ˢ (audience read P f y)).card ≤ ((D * (m*d)+1)*d)^2 := by
  rw [card_product,sq]
  exact Nat.mul_le_mul (audience_size read degree P f x) (audience_size read degree P f y)

end
end JS.Assign
