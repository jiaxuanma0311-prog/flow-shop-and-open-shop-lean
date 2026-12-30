import JobShop.AssignLoad

namespace JS.Assign
open Finset
open scoped Classical
noncomputable section

variable {R B I O J : Type} {D A U m d : ℕ}

/-- Greedy coloring of a co-occurrence graph. Omit self-conflicts at insertion. -/
theorem greedy [Fintype O] (N : O → Finset O) {n : ℕ}
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (deg : ∀ x, (N x).card ≤ n) :
    ∃ color : O → Fin (n+1), ∀ x y, y ∈ N x → color x = color y → x = y := by
  suffices ∀ s : Finset O, ∃ color : O → Fin (n+1),
      ∀ x ∈ s, ∀ y ∈ s, y ∈ N x → color x = color y → x = y by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨f,hf⟩ := ih
    have lt : ((N x).image f).card < Fintype.card (Fin (n+1)) :=
      by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (card_image_le.trans (deg x))
    obtain ⟨a,ha⟩ := fresh lt
    refine ⟨Function.update f x a,?_⟩
    intro y hy z hz hn he
    by_cases hy' : y = x
    · subst y
      by_cases hz' : z = x
      · exact hz'.symm
      rw [Function.update_self, Function.update_of_ne hz'] at he
      exact (ha (mem_image.mpr ⟨z,hn,he.symm⟩)).elim
    rw [Function.update_of_ne hy'] at he
    by_cases hz' : z = x
    · subst z
      rw [Function.update_self] at he
      exact (ha (mem_image.mpr ⟨y,symm _ _ hn,he⟩)).elim
    rw [Function.update_of_ne hz'] at he
    exact hf _ ((mem_insert.mp hy).resolve_left hy') _ ((mem_insert.mp hz).resolve_left hz') hn he

def exposure (read : R → Finset B) [Fintype R] (P : Fin m → J → Equiv.Perm J)
    (f : R ⊕ B → Word J d) (b : B) : Finset J :=
  audience read P f (.inr b) ∪
    (univ.filter fun r => b ∈ read r).biUnion (fun r => audience read P f (.inl r))

variable [Fintype R] [Fintype B] [Fintype J] [Nonempty J] [Fintype I] [Fintype O]

omit [Fintype J] [Nonempty J] in
lemma exposure_iff (read : R → Finset B) (P : Fin m → J → Equiv.Perm J)
    (f : R ⊕ B → Word J d) (b : B) (x : J) :
    x ∈ exposure read P f b ↔ b ∈ used read P f x := by simp [exposure,used]

omit [Fintype B] [Fintype J] [Nonempty J] in
theorem exposure_size (read : R → Finset B)
    (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (P : Fin m → J → Equiv.Perm J) (f : R ⊕ B → Word J d) (b : B) :
    (exposure read P f b).card ≤ (D+1) * ((D*(m*d)+1)*d) := by
  apply (card_union_le _ _).trans
  rw [add_mul,one_mul,add_comm (D * _)]
  apply Nat.add_le_add (audience_size read degree P f _)
  apply le_trans _ (Nat.mul_le_mul_right _ (degree b))
  exact card_biUnion_le_card_mul _ _ _ (fun r _ => audience_size read degree P f _)

def Incidence (D m d : ℕ) := 27 * ((D+1) * ((D*(m*d)+1)*d))

omit [Fintype J] [Nonempty J] in
theorem color (read : R → Finset B) (obj : B → O)
    (P : I → Fin m → J → Equiv.Perm J) (f : I → R ⊕ B → Word J d)
    (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (fiber : ∀ b, (univ.filter fun c => obj b = obj c).card ≤ 27)
    (load : ∀ i x, (used read (P i) (f i) x).card ≤ U) :
    ∃ color : I × O → Fin (Incidence D m d * U * Fintype.card I + 1),
      ∀ i j x b c, b ∈ used read (P i) (f i) x → c ∈ used read (P j) (f j) x →
        color (i,obj b) = color (j,obj c) → (i,obj b) = (j,obj c) := by
  let touchObj (u : I × O) := (univ.filter fun b => u.2 = obj b).biUnion
      (exposure read (P u.1) (f u.1))
  let jobObj (x : J) := univ.biUnion fun i =>
    (used read (P i) (f i) x).image (fun b => (i,obj b))
  have he : ∀ x u, u ∈ jobObj x ↔ x ∈ touchObj u := by
    rintro x ⟨i,o⟩
    simp only [jobObj,touchObj,mem_biUnion,mem_univ,true_and,mem_image,Prod.mk.injEq,
      mem_filter,exposure_iff]
    exact ⟨by rintro ⟨j,b,h,rfl,rfl⟩; exact ⟨b,rfl,h⟩,
      by rintro ⟨b,rfl,h⟩; exact ⟨_,b,h,rfl,rfl⟩⟩
  have ht : ∀ u, (touchObj u).card ≤ Incidence D m d := by
    intro u
    have ho : (univ.filter fun b => u.2 = obj b).card ≤ 27 := by
      by_cases h : ∃ b, u.2 = obj b
      · obtain ⟨b,hb⟩ := h
        rw [hb]; exact fiber b
      push_neg at h
      simp [h]
    exact (card_biUnion_le_card_mul _ _ _ (fun b _ => exposure_size read degree _ _ b)).trans
      (Nat.mul_le_mul_right _ ho)
  have hj : ∀ x, (jobObj x).card ≤ U * Fintype.card I := by
    intro x
    rw [mul_comm,← card_univ]
    exact card_biUnion_le_card_mul _ _ _ (fun i _ => card_image_le.trans (load i x))
  let N (u : I × O) := (touchObj u).biUnion jobObj
  have hs : ∀ u v, v ∈ N u → u ∈ N v := by
    intro u v h
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨x,(he _ _).mp hv,(he _ _).mpr hx⟩
  have hd : ∀ u, (N u).card ≤ Incidence D m d * U * Fintype.card I := by
    intro u
    rw [mul_assoc]
    exact (card_biUnion_le_card_mul _ _ _ (fun x _ => hj x)).trans (Nat.mul_le_mul_right _ (ht u))
  obtain ⟨cl,hcl⟩ := greedy N hs hd
  refine ⟨cl,?_⟩
  intro i j x b c hb hc
  apply hcl
  exact mem_biUnion.mpr ⟨x,(he _ _).mp (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image.mpr ⟨b,hb,rfl⟩⟩),
    mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨c,hc,rfl⟩⟩⟩

end
end JS.Assign
