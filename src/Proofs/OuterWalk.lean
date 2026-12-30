import Walk
import Mathlib.Tactic.NormNum
namespace SharpFlow
open FlowShop.Walk Finset Real
open scoped Classical
noncomputable section
variable {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z]

def freq (A : Finset X) := (A.card : ℝ) / Fintype.card X

omit [Nonempty X] in
theorem as_density (A : Finset X) : density (fun x => decide (x ∈ A)) = freq A := by
  rw [density_card]
  simp [freq]

theorem freq_diff (A B : Finset X) : freq A ≤ freq (A \ B) + freq B := by
  have u : A ⊆ A \ B ∪ B := by
    intro x h
    by_cases g : x ∈ B
    · exact mem_union_right _ g
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,g⟩)
  have le := (card_le_card u).trans (card_union_le _ _)
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

variable (step : X → Z → X)
def miss (A : Finset X) := univ.filter fun y => ∀ x ∈ A, ∀ z, step x z ≠ y

theorem small_miss (h : Mixing (transition step) (1/32)) (A : Finset X) (big : 1/8 ≤ freq A) :
    freq (miss step A) ≤ 1/128 := by
  let B := miss step A
  let a := fun x => decide (x ∈ A)
  let b := fun x => decide (x ∈ B)
  have z : avg (fun x => indicator a x * transition step (indicator b) x) = 0 := by
    have eq (x : X) : indicator a x * transition step (indicator b) x = 0 := by
      by_cases mem : x ∈ A
      · have q (t : Z) : step x t ∉ B := by
          intro hin
          exact (mem_filter.mp hin).2 x mem t rfl
        simp [transition,avg,indicator,b,q]
      · simp [indicator,a,mem]
    simp [avg,eq]
  have u := h (indicator a) (indicator b)
  rw [z, zero_sub, abs_neg, indicator_l2,indicator_l2] at u
  change |density a * density b| ≤ _ at u
  have da : density a = freq A := as_density A
  have db : density b = freq B := as_density B
  rw [da,db] at u
  have na : 0 ≤ freq A := by linarith
  have nb : 0 ≤ freq B := by unfold freq; positivity
  rw [abs_of_nonneg (mul_nonneg na nb),mul_assoc,← Real.sqrt_mul na] at u
  have root := Real.sq_sqrt (mul_nonneg na nb)
  have bound : √(freq A*freq B) ≤ 1/32 := by nlinarith
  change freq B ≤ _
  nlinarith [mul_le_mul_of_nonneg_right big nb,Real.sqrt_nonneg (freq A*freq B)]

/-- There is an edge at every step of the word. Repeated ports are
    allowed. The walk may be chosen after the target sets are known. -/
def Word (step : X → Z → X) (P : ℕ) (x : ℕ → X) :=
  ∀ i, i+1 < P → ∃ z, step (x i) z = x (i+1)

theorem hit (h : Mixing (transition step) (1/32)) (A : ℕ → Finset X)
    {P : ℕ} (pos : 0 < P) (dense : ∀ i, i < P → 1/4 ≤ freq (A i)) :
    ∃ x, Word step P x ∧ ∀ i, i < P → x i ∈ A i := by
  have go (k : ℕ) (hk : k < P) : ∃ B : Finset X, 1/8 ≤ freq B ∧
      ∀ y ∈ B, ∃ x, Word step (k+1) x ∧ (∀ i, i ≤ k → x i ∈ A i) ∧ x k = y := by
    induction k with
    | zero =>
      refine ⟨A 0,by linarith [dense 0 pos],fun y hy =>
        ⟨fun _ => y,fun i hi => by omega,?_,rfl⟩⟩
      intro i hi
      have : i = 0 := by omega
      exact this.symm ▸ hy
    | succ k ih =>
      obtain ⟨B,size,R⟩ := ih (by omega)
      refine ⟨A (k+1) \ miss step B,?_,?_⟩
      · linarith [small_miss step h B size, freq_diff (A (k+1)) (miss step B),dense _ hk]
      intro y hy
      obtain ⟨yes,no⟩ := mem_sdiff.mp hy
      have found : ∃ t ∈ B, ∃ z, step t z = y := by
        by_contra! never
        exact no (mem_filter.mpr ⟨mem_univ _,never⟩)
      obtain ⟨t,ht,z,eq⟩ := found
      obtain ⟨x,w,hitx,xt⟩ := R _ ht
      refine ⟨fun i => if i ≤ k then x i else y,?_,?_,by simp⟩
      · intro i hi
        by_cases g : i = k
        · subst i
          exact ⟨z,by simp [xt,eq]⟩
        · simpa [show i ≤ k by omega,show i+1 ≤ k by omega] using w i (by omega)
      · intro i hi
        by_cases g : i ≤ k
        · simpa [g] using hitx i g
        · have : i = k+1 := by omega
          subst i
          simpa using yes
  obtain ⟨B,big,R⟩ := go (P-1) (by omega)
  have nz : B.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e] at big
    norm_num [freq] at big
  obtain ⟨y,hy⟩ := nz
  obtain ⟨x,w,r,_⟩ := R _ hy
  rw [Nat.sub_add_cancel pos] at w
  exact ⟨x,w,fun i hi => r i (by omega)⟩

end
end SharpFlow
