import JointPath
namespace FlowShop.CurrentPaths.Joint.Greedy
open Finset Kernel
noncomputable section
variable {T L : ℕ} (A : Finset (ℕ × ℕ))

/-- Slot zero is the blank initial slot. T+1 is absorbing. -/
def candidates (x : ℕ) (t : Clock T) :=
  insert (Fin.last (T+1)) (univ.filter fun u : Clock T => t < u ∧ (x,u.val) ∈ A)
def step (x : ℕ) (t : Clock T) : Clock T :=
  (candidates A x t).min' (by exact ⟨_,mem_insert_self _ _⟩)
theorem spec (x : ℕ) (t : Clock T) :
    step A x t = Fin.last (T+1) ∨ (t < step A x t ∧ (x,(step A x t).val) ∈ A) := by
  have e : step A x t ∈ candidates A x t := min'_mem _ _
  simpa [candidates] using e
theorem advances (x : ℕ) (t : Clock T) : t ≤ step A x t := by
  rcases spec A x t with e|h
  · rw [e]; exact Fin.le_last _
  · exact h.1.le
theorem mono (x : ℕ) : Monotone (step (T:=T) A x) := by
  intro a b h
  apply min'_le
  rcases spec A x b with e|⟨u,v⟩
  · exact mem_insert.mpr (Or.inl e)
  · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,h.trans_lt u,v⟩))

theorem valid (x : ℕ) (t : Clock T) (fin : (step A x t).val < T+1) :
    t < step A x t ∧ (x,(step A x t).val) ∈ A := by
  rcases spec A x t with e|h
  · rw [e] at fin; exact (lt_irrefl _ fin).elim
  · exact h

def run : List ℕ → Clock T → Clock T
  | [], t => t
  | x::xs, t => run xs (step A x t)
theorem after (xs : List ℕ) (t : Clock T) : t ≤ run A xs t := by
  induction xs generalizing t with
  | nil => exact le_rfl
  | cons x xs ih => exact (advances A x t).trans (ih _)

theorem sublist {xs ys : List ℕ} {a b : Clock T} (sub : xs.Sublist ys) (h : a ≤ b) :
    run A xs a ≤ run A ys b := by
  induction sub generalizing a b with
  | slnil => exact h
  | cons x _ ih => exact ih (h.trans (advances A x b))
  | cons₂ x _ ih => exact ih (mono A x h)

theorem reads {u : Clock T} (x : Fin L → ℕ) (hu : u.val < T+1)
    (hs : ∃ t : Fin L → Clock T, StrictMono t ∧ ∀ i,
      u < t i ∧ (t i).val < T+1 ∧ (x i,(t i).val) ∈ A) :
    (run A (List.ofFn x) u).val < T+1 := by
  obtain ⟨t,inc,h⟩ := hs
  induction L generalizing u with
  | zero =>
    simpa [run] using hu
  | succ n ih =>
    rw [List.ofFn_succ,run]
    have e : step A (x 0) u ≤ t 0 :=
      min'_le _ _ (mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_univ _,(h 0).1,(h 0).2.2⟩)))
    refine ih (fun i => x i.succ) (Nat.lt_of_le_of_lt e (h 0).2.1) (fun i => t i.succ)
      (fun _ _ lt => inc (Fin.succ_lt_succ_iff.mpr lt)) ?_
    exact fun i => ⟨e.trans_lt (inc (Fin.succ_pos i)),(h _).2⟩

theorem finish (x : Fin L → ℕ) (h : SharpFlow.Window.Reads x A)
    (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ T) :
    (run A (List.ofFn x) (0 : Clock T)).val < T+1 := by
  obtain ⟨f,inc,hf⟩ := h
  refine reads A x (by simp) ⟨fun i => ⟨f i,by have := (rangeT _ (hf i)).2; simp; omega⟩,?_,?_⟩
  · exact fun _ _ h => inc h
  · intro i
    exact ⟨(rangeT _ (hf i)).1,Nat.lt_succ_of_le (rangeT _ (hf i)).2,hf i⟩

open scoped Classical in
theorem unadjusted {Ω : Type} (p : Law Ω) (raw : Ω → List ℕ)
    (pad : Ω → Fin L → ℕ) (positive : 0 < L)
    (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ T)
    (inserted : ∀ i, (raw i).length ≤ L → (raw i).Sublist (List.ofFn (pad i)))
    (short : p.E (fun i => ((raw i).length:ℝ)) ≤ L*(3/10:ℝ))
    (success : 3/4 ≤ p.E (fun i => if SharpFlow.Window.Reads (pad i) A then 1 else 0)) :
    9/20 ≤ p.E (fun i => bit (T+1) (run A (raw i) (0:Clock T))) := by
  let post := fun i => if SharpFlow.Window.Reads (pad i) A then (1:ℝ) else 0
  let pre := fun i => bit (T+1) (run A (raw i) (0:Clock T))
  have lp : 0 < (L:ℝ) := by positivity
  have pt (i) : (L:ℝ)*(post i-pre i) ≤ ((raw i).length:ℝ) := by
    by_cases e : (raw i).length ≤ L
    · have v : post i ≤ pre i := by
        unfold post pre bit
        split
        · next h =>
          rw [if_pos (Nat.lt_of_le_of_lt (sublist A (inserted i e) le_rfl) (finish A _ h rangeT))]
        · split <;> norm_num
      exact (mul_nonpos_of_nonneg_of_nonpos lp.le (sub_nonpos.mpr v)).trans (by positivity)
    · have m : post i-pre i ≤ 1 := by
        unfold post pre bit; split <;> split <;> norm_num
      exact (mul_le_of_le_one_right lp.le m).trans (by exact_mod_cast le_of_not_ge e)
  have eq := (p.mono (f:=fun i => (L:ℝ)*(post i-pre i)) (fun i => pt (p.read i))).trans short
  rw [Law.scale,Law.minus] at eq
  change 3/4 ≤ p.E post at success
  change 9/20 ≤ p.E pre
  linarith [le_of_mul_le_mul_left eq lp]
end
end FlowShop.CurrentPaths.Joint.Greedy

