import T2.SchedCounter

namespace FinalT2.Counter
open FlowShop FlowShop.Game SharpFlow Finset
open FlowShop.Walk (l2 nn square transition Mixing indicator density cauchy)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
variable {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

def score (step : X → Z → X) (A : ℕ → ℕ → X → Bool) :
    (t : ℕ) → ℕ → ℕ → X → (Fin t → Z) → ℝ
  | 0,i,w,x,_ => indicator (A i w) x
  | t+1,i,w,x,z => indicator (A i w) x +
      score step A t (i+1) (next (A i) w x) (step x (z 0)) (fun j => z j.succ)

def future (step : X → Z → X) (A : ℕ → ℕ → X → Bool) (t i w : ℕ) (x : X) :=
  avg (score step A t i w x)

omit [Fintype X] [Nonempty X] in
theorem recur (step : X → Z → X) (A : ℕ → ℕ → X → Bool) (t i w : ℕ) (x : X) :
    future step A (t+1) i w x = indicator (A i w) x +
      transition step (future step A t (i+1) (next (A i) w x)) x := by
  change Walk.avg (score step A (t+1) i w x) = _
  rw [Walk.avg_equiv (Fin.consEquiv (fun _ : Fin (t+1) => Z)), Walk.avg_prod]
  have e (z : Z) (u : Fin t → Z) :
      score step A (t+1) i w x ((Fin.consEquiv (fun _ : Fin (t+1) => Z)) (z,u)) =
        indicator (A i w) x + score step A t (i+1) (next (A i) w x) (step x z) u := by
    simp [score,Fin.consEquiv]
  change avg (fun z => avg (fun u =>
    score step A (t+1) i w x ((Fin.consEquiv (fun _ : Fin (t+1) => Z)) (z,u)))) = _
  simp_rw [e,avg_add,avg_const]
  rfl

theorem future_bound (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (A : ℕ → ℕ → X → Bool) (b : ℕ → ℝ) (t i : ℕ)
    (mass : ∀ j, i ≤ j → j ≤ i+t → ∀ w, density (A j w) ≤ b j) :
    Good (future step A t i) (∑ j ∈ range (t+1), (b (i+j) + 1/40)) := by
  induction t generalizing i with
  | zero =>
    have e : future step A 0 i = fun w => indicator (A i w) := by
      funext w x
      simp [future,score,avg_const]
    rw [e]
    simpa using test (A i) _ (mass i le_rfl (by omega))
  | succ t ih =>
    have v := ih (i+1) (fun j hj hk => mass j (by omega) (by omega))
    have e : future step A (t+1) i =
        fun w x => indicator (A i w) x +
          transition step (future step A t (i+1) (next (A i) w x)) x :=
      funext fun w => funext fun x => recur _ _ _ _ _ _
    rw [e,sum_range_succ',add_comm _ (b (i+0) + 1/40),Nat.add_zero]
    have eq (j : ℕ) : i+(j+1) = i+1+j := by omega
    rw [show (∑ j ∈ range (t+1), (b (i+(j+1)) + 1/40)) =
        ∑ j ∈ range (t+1), (b (i+1+j) + 1/40) from
      sum_congr rfl (fun j _ => by rw [eq j])]
    exact add (test _ _ (mass i le_rfl (by omega))) (propagate _ mix _ v)

theorem walk_bound (step : X → Z → X) (mix : Mixing (transition step) (1/32))
    (A : ℕ → ℕ → X → Bool) (b : ℕ → ℝ) (t : ℕ)
    (mass : ∀ j, j < t+1 → ∀ w, density (A j w) ≤ b j) :
    avg (fun u : Paths X Z t => score step A t 0 0 u.1 u.2) ≤
      ∑ j ∈ range (t+1), (b j + 1/40) := by
  have h := mean_bound (future_bound step mix A b t 0 (fun j _ hj => mass j (by omega))) 0
  simp only [Nat.zero_add] at h
  change Walk.avg (fun u : Paths X Z t => score step A t 0 0 u.1 u.2) ≤ _
  rw [Walk.avg_prod]
  exact h
def guarded (W : ℕ) (A : ℕ → ℕ → X → Bool) (i w : ℕ) (x : X) :=
  if w < W then A i w x else false

omit [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
theorem nonneg (step : X → Z → X) (A : ℕ → ℕ → X → Bool)
    (t i w : ℕ) (x : X) (z : Fin t → Z) : 0 ≤ score step A t i w x z := by
  have q (i w x) : 0 ≤ indicator (A i w) x := by unfold indicator; split <;> simp
  induction t generalizing i w x with
  | zero => rw [score]; exact q _ _ _
  | succ t ih =>
    rw [score]
    exact add_nonneg (q _ _ _) (ih _ _ _ _)

omit [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
theorem timely {W L : ℕ} (step : X → Z → X) (A : ℕ → ℕ → X → Bool)
    (t i w : ℕ) (x : X) (z : Fin t → Z) (a b : ℕ → ℕ)
    (valid : ∀ j, j < t+1 → a j < b j ∧ b j ≤ W*L)
    (prog : ∀ j k, j < k → k < t+1 → b j ≤ a k)
    (visit : ∀ j, j < t+1 → ∀ w, w < W → w*L ≤ a j → b j ≤ (w+1)*L →
       A (i+j) w (Inner.letter step t x z j) = true)
    (start : w*L ≤ a 0) :
    (t:ℝ)+1+(w:ℝ) < W + score step (guarded W A) t i w x z := by
  induction t generalizing i w x a b with
  | zero =>
    rw [score,Nat.cast_zero]
    have h := valid 0 (by omega)
    have lt : w < W := Nat.lt_of_mul_lt_mul_right (start.trans_lt (h.1.trans_le h.2))
    rw [indicator,guarded,if_pos lt]
    by_cases p : A i w x = true
    · rw [if_pos p]; exact_mod_cast (by omega : 0+1+w < W+1)
    · rw [if_neg p]
      have d : (w+1)*L < b 0 := lt_of_not_ge (fun q => p (by
        simpa [Inner.letter] using visit 0 (by omega) w lt start q))
      have : w+1 < W := Nat.lt_of_mul_lt_mul_right (d.trans_le h.2)
      exact_mod_cast (by omega : 0+1+w < W+0)
  | succ t ih =>
    rw [score]
    have h := valid 0 (by omega)
    have lt : w < W := Nat.lt_of_mul_lt_mul_right (start.trans_lt (h.1.trans_le h.2))
    have cont : next (guarded W A i) w x * L ≤ a 1 := by
      apply le_trans _ (prog 0 1 (by omega) (by omega))
      rw [next,guarded,if_pos lt]
      split
      · exact start.trans h.1.le
      · rename_i p
        exact (lt_of_not_ge (fun q => p (by
          simpa [Inner.letter] using visit 0 (by omega) w lt start q))).le
    have v := ih (i+1) (next (guarded W A i) w x) (step x (z 0)) (fun j => z j.succ)
      (fun j => a (j+1)) (fun j => b (j+1)) (fun j hj => valid _ (by omega))
      (fun j k hj hk => prog _ _ (by omega) (by omega))
      (fun j hj v hv lo hi => by
        simpa only [Inner.letter,show i+(j+1) = i+1+j by omega] using
          visit (j+1) (by omega) v hv lo hi) cont
    cases e : guarded W A i w x <;> simp [next,indicator,e] at v ⊢ <;> linarith

#print axioms timely
end
end FinalT2.Counter
