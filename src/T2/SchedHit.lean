import T2.SchedScore

namespace FinalT2.Counter
open FlowShop FlowShop.Game SharpFlow Finset
open FlowShop.Walk (l2 nn square transition Mixing indicator indicator_l2 density cauchy)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
variable {X Z B U : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]
    [Fintype B] [Nonempty B] [Fintype U]

theorem missed {W L t : ℕ} (step : X → Z → X)
    (mix : Mixing (transition step) (1/32)) (A : ℕ → ℕ → X → Bool)
    (best : ℕ → ℝ) (nn : ∀ i, 0 ≤ best i)
    (mass : ∀ j, j < t+1 → ∀ w, w < W → density (A j w) ≤ best j) :
    ((t+1:ℕ):ℝ) - W - ((∑ j ∈ range (t+1), best j) + ((t+1:ℕ):ℝ)/40) ≤
      ((t+1:ℕ):ℝ) * avg (fun u : Paths X Z t => ind (¬ Inner.Traversed step W L A u)) := by
  have mc (j) (hj : j < t+1) (w) : density (guarded W A j w) ≤ best j := by
    by_cases h : w < W
    · unfold guarded; simp only [if_pos h]; exact mass j hj w h
    · simpa [density,Walk.avg,guarded,h,indicator] using nn j
  have upper := walk_bound step mix (guarded W A) best t mc
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at upper
  have lower (u : Paths X Z t) :
      ((t+1:ℕ):ℝ) - W - score step (guarded W A) t 0 0 u.1 u.2 ≤
        ((t+1:ℕ):ℝ) * ind (¬ Inner.Traversed step W L A u) := by
    by_cases h : Inner.Traversed step W L A u
    · simp only [ind,not_not,h,not_true_eq_false,if_false,mul_zero]
      obtain ⟨a,b,ok,prog,inside⟩ := h
      have q := timely step A t 0 0 u.1 u.2 a b ok prog
        (by simpa only [Nat.zero_add] using inside) (by simp)
      push_cast at q ⊢
      linarith
    · rw [show ind _ = 1 from if_pos h,mul_one]
      linarith only [Nat.cast_nonneg (α:=ℝ) W,nonneg step (guarded W A) t 0 0 u.1 u.2]
  have lo := avg_mono lower
  rw [avg_sub,avg_const,avg_mul] at lo
  linarith

open Real
variable (step : X → Z → X)
omit [Nonempty Z] in
theorem small_miss32 (h : Mixing (transition step) (1/32)) (A : Finset X) (big : 1/32 ≤ freq A) :
    freq (miss step A) ≤ 1/32 := by
  let B := miss step A
  let a := fun x => decide (x ∈ A)
  let b := fun x => decide (x ∈ B)
  have z : Walk.avg (fun x => indicator a x * transition step (indicator b) x) = 0 := by
    have eq (x : X) : indicator a x * transition step (indicator b) x = 0 := by
      by_cases mem : x ∈ A
      · have q (t : Z) : step x t ∉ B := by
          intro hin
          exact (mem_filter.mp hin).2 x mem t rfl
        simp [transition,Walk.avg,indicator,b,q]
      · simp [indicator,a,mem]
    simp [Walk.avg,eq]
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

omit [Nonempty Z] in
theorem hit16 (h : Mixing (transition step) (1/32)) (A : ℕ → Finset X)
    {P : ℕ} (pos : 0 < P) (dense : ∀ i, i < P → 1/16 ≤ freq (A i)) :
    ∃ x, Word step P x ∧ ∀ i, i < P → x i ∈ A i := by
  have go (k : ℕ) (hk : k < P) : ∃ B : Finset X, 1/32 ≤ freq B ∧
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
      · linarith [small_miss32 step h B size, freq_diff (A (k+1)) (miss step B),dense _ hk]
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

theorem many {W L t : ℕ} (few : 2^18*W ≤ t+1)
    (mix : Mixing (transition step) (1/32))
    (A : B → ℕ → ℕ → X → Bool)
    (best : B → ℕ → ℝ) (nn : ∀ v i, 0 ≤ best v i)
    (mass : ∀ v j, j < t+1 → ∀ w, w < W → density (A v j w) ≤ best v j)
    (energy : avg (fun v => ∑ j ∈ range (t+1), best v j) ≤
      ((t+1:ℕ):ℝ)*(8/9+1/256)) :
    1/16 ≤ freq (univ.filter (fun v : B × Paths X Z t =>
      ¬ Inner.Traversed step W L (A v.1) v.2)) := by
  let f := fun v (u : Paths X Z t) => ind (¬ Inner.Traversed step W L (A v) u)
  have h := avg_mono (fun v => missed (t:=t) (W:=W) (L:=L) step mix (A v)
    (best v) (nn v) (mass v))
  rw [avg_sub,avg_const,avg_add,avg_const,avg_mul] at h
  have eq : avg (fun v => avg (f v)) = freq (univ.filter
      (fun v : B × Paths X Z t => ¬ Inner.Traversed step W L (A v.1) v.2)) := by
    rw [avg_flip]
    have eq2 := avg_prod (fun v : B × Paths X Z t => f v.1 v.2)
    rw [← eq2]
    have pr {D : Type} [Fintype D] (p : D → Prop) [DecidablePred p] :
        avg (fun x => ind (p x)) = freq (univ.filter p) := by
      have eq (x) : ind (p x) = if p x then 1 else 0 := by
        by_cases z : p x <;> simp [ind,z]
      simp only [avg,cardR,eq,sum_boole,freq]
    exact pr (fun v : B × Paths X Z t => ¬ Inner.Traversed step W L (A v.1) v.2)
  rw [← eq]
  have small : (2:ℝ)^18*W ≤ ((t+1:ℕ):ℝ) := by exact_mod_cast few
  apply le_of_mul_le_mul_left _ (show 0 < ((t+1:ℕ):ℝ) by positivity)
  unfold f
  linarith only [h,energy,small,Nat.cast_nonneg (α:=ℝ) W]

theorem avoid {W L t : ℕ} (few : 2^18*W ≤ t+1)
    (outer : B × Paths X Z t → U → B × Paths X Z t)
    (imix : Mixing (transition step) (1/32)) (omix : Mixing (transition outer) (1/32))
    (A : ℕ → B → ℕ → ℕ → X → Bool)
    (best : ℕ → B → ℕ → ℝ) (nn : ∀ i v j, 0 ≤ best i v j)
    (mass : ∀ i v j, j < t+1 → ∀ w, w < W → density (A i v j w) ≤ best i v j)
    (energy : ∀ i, i < t+1 → avg (fun v => ∑ j ∈ range (t+1), best i v j)
      ≤ ((t+1:ℕ):ℝ)*(8/9+1/256)) :
    ∃ x, Word outer (t+1) x ∧ ∀ i, i < t+1 →
      ¬Inner.Traversed step W L (A i (x i).1) (x i).2 := by
  let H := fun i => univ.filter (fun v : B × Paths X Z t =>
      ¬ Inner.Traversed step W L (A i v.1) v.2)
  obtain ⟨x,word,g⟩ := hit16 outer omix H (Nat.succ_pos t)
    (fun i hi => many (L:=L) step few imix (A i) (best i) (nn i) (mass i) (energy i hi))
  exact ⟨x,word,fun i hi => (mem_filter.mp (g i hi)).2⟩

#print axioms avoid
end
end FinalT2.Counter
