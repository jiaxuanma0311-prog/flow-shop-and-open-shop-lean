import JobShop.AssignPrefix

namespace JS.Assign
open Finset
open scoped Classical
noncomputable section
variable {J S : Type} [Fintype J] [Nonempty J] {d : ℕ}
abbrev Word (J : Type) (d : ℕ) := Fin d → J

/-- A union bound over coordinates proved by overwriting one symbol. -/
def touches (d : ℕ) (X : Finset J) : Finset (Word J d) :=
  univ.filter fun w => ∃ i, w i ∈ X

omit [Nonempty J] in
theorem touches_size (d : ℕ) (X : Finset J) :
    (touches d X).card * Fintype.card J ≤ d * (X.card * Fintype.card (Word J d)) := by
  let bad (i : Fin d) := univ.filter fun w : Word J d => w i ∈ X
  have single : ∀ i, (bad i).card * Fintype.card J ≤ X.card * Fintype.card (Word J d) := by
    intro i
    rw [← card_univ, ← card_univ, ← card_product, ← card_product]
    apply card_le_card_of_injOn (fun p => (p.1 i, Function.update p.1 i p.2))
    · intro p hp
      exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hp).1).2, mem_univ _⟩
    · rintro ⟨w,a⟩ _ ⟨v,b⟩ _ he
      simp only [Prod.mk.injEq] at he
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hj : j = i
        · subst j; exact he.1
        · simpa [hj] using congrFun he.2 j
      · simpa using congrFun he.2 i
  have eq : touches d X = univ.biUnion bad := by ext; simp [touches,bad]
  rw [eq]
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  exact (sum_le_sum fun i _ => single i).trans (by simp)

def posts (V : Finset (Equiv.Perm J)) (w : Word J d) : Finset J :=
  V.biUnion fun e => univ.image fun i => e (w i)

omit [Fintype J] [Nonempty J] in
lemma posts_size (V : Finset (Equiv.Perm J)) (w : Word J d) :
    (posts V w).card ≤ V.card * d :=
  card_biUnion_le_card_mul _ _ _ (by intro e _; exact card_image_le.trans (by simp))

def Separated (V : (S → Word J d) → S → Finset (Equiv.Perm J))
    (N : S → Finset S) (q : List S) (f : S → Word J d) : Prop :=
  ∀ x ∈ q, ∀ y ∈ q, x ≠ y → y ∈ N x → Disjoint (posts (V f x) (f x)) (posts (V f y) (f y))

def ban (V : (S → Word J d) → S → Finset (Equiv.Perm J))
    (N : S → Finset S) (f : S → Word J d) (x : S) : Finset J :=
  (N x).biUnion fun y => (V f x).biUnion fun e =>
    (posts (V f y) (f y)).image e.symm

theorem avoidance_step {D K : ℕ}
    (V : (S → Word J d) → S → Finset (Equiv.Perm J)) (N : S → Finset S)
    (symm : ∀ x y, y ∈ N x → x ∈ N y) (degree : ∀ x, (N x).card ≤ D)
    (bound : ∀ f x, (V f x).card ≤ K)
    (large : 2 * (d * (D * (K * (K * d)))) ≤ Fintype.card J)
    (q : List S) (x : S) (hx : x ∉ q)
    (f : S → Word J d) (hf : Separated V N q f)
    (stable : ∀ w y, y ∈ q ++ [x] → V (Function.update f x w) y = V f y) :
    ∃ bad : Finset (Word J d), 2 * bad.card ≤ Fintype.card (Word J d) ∧
      ∀ w ∉ bad, Separated V N (q ++ [x]) (Function.update f x w) := by
  refine ⟨touches d (ban V N f x),?_,?_⟩
  · have hb : (ban V N f x).card ≤ D * (K * (K*d)) := by
      apply le_trans _ (Nat.mul_le_mul_right _ (degree x))
      apply card_biUnion_le_card_mul
      intro y _
      apply le_trans _ (Nat.mul_le_mul_right _ (bound f x))
      apply card_biUnion_le_card_mul
      intro e _
      exact card_image_le.trans ((posts_size _ _).trans (Nat.mul_le_mul_right _ (bound f y)))
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := J))
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left 2 (touches_size d (ban V N f x))).trans
    rw [← mul_assoc d, ← mul_assoc, mul_comm (Fintype.card (Word J d))]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)).trans large)
  intro w hw
  have sep : ∀ y ∈ N x, Disjoint (posts (V f x) w) (posts (V f y) (f y)) := by
    intro y hy
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    apply hw
    exact mem_filter.mpr ⟨mem_univ _,i,mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr
      ⟨e,he,mem_image.mpr ⟨_,ha',e.symm_apply_apply _⟩⟩⟩⟩
  have old : ∀ y ∈ q, Function.update f x w y = f y :=
    fun _ hy => Function.update_of_ne (by rintro rfl; contradiction) _ _
  intro y hy z hz hne hzN
  rw [stable w y hy, stable w z hz]
  simp only [List.mem_append,List.mem_singleton] at hy hz
  rcases hy with hy | rfl <;> rcases hz with hz | rfl
  · rw [old _ hy,old _ hz]; exact hf _ hy _ hz hne hzN
  · rw [old _ hy,Function.update_self]; exact (sep _ (symm _ _ hzN)).symm
  · rw [Function.update_self,old _ hz]; exact sep _ hzN
  · contradiction

end
end JS.Assign
