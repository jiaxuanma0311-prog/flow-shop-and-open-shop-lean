import WindowSequences
namespace SharpFlow.Inner
open FlowShop.Walk Finset
open scoped Classical
noncomputable section
variable {P W : ℕ}

/-- Use W as a sentinel value for the successor of the final slot. -/
def tick (f : Fin P → Fin W) (i : ℕ) : ℕ :=
  if h : i < P then (f ⟨i,h⟩).val else W

theorem tick_le (f : Fin P → Fin W) (i : ℕ) : tick f i ≤ W := by
  unfold tick
  split
  · exact (Fin.isLt _).le
  · exact le_rfl

theorem tick_mono {f : Fin P → Fin W} (hf : Monotone f) (i : ℕ) :
    tick f i ≤ tick f (i+1) := by
  unfold tick
  split
  · split
    · exact hf (by exact Nat.le_succ _)
    · exact (Fin.isLt _).le
  · split
    · omega
    · exact le_rfl

theorem jump_total (f : Fin P → Fin W) :
    (∑ i ∈ range P, ((tick f (i+1):ℝ)-tick f i)) ≤ (W:ℝ) := by
  rw [sum_range_sub (fun i => (tick f i:ℝ))]
  exact sub_le_self _ (Nat.cast_nonneg _) |>.trans (Nat.cast_le.mpr (tick_le f _))

/-- A timed traversal determines its own monotone witness. In-window
    completion is non-strict, but starts precede their completions. -/
theorem partition {L : ℕ} (a b : ℕ → ℕ) (positive : 0 < L)
    (valid : ∀ i, i < P → a i < b i ∧ b i ≤ W*L)
    (progress : ∀ i j, i < j → j < P → b i ≤ a j) :
    ∃ f : Fin P → Fin W, Monotone f ∧ ∀ i, i < P →
      tick f i = tick f (i+1) → tick f i * L ≤ a i ∧ b i ≤ (tick f i+1)*L := by
  let f : Fin P → Fin W := fun i =>
    ⟨a i.val / L,(Nat.div_lt_iff_lt_mul positive).mpr ((valid i i.isLt).1.trans_le
      (valid i i.isLt).2)⟩
  have e (i : ℕ) (hi : i < P) : tick f i = a i / L := by rw [tick,dif_pos hi]
  refine ⟨f,?_,?_⟩
  · intro i j le
    rcases le.eq_or_lt with eq|lt
    · exact eq ▸ le_rfl
    · exact Nat.div_le_div_right
        (((valid i i.isLt).1.le).trans (progress i j lt j.isLt))
  · intro i hi same
    have next : i+1 < P := by
      by_cases hn : i+1 < P
      · exact hn
      have z : tick f i < W := by rw [tick,dif_pos hi]; exact Fin.isLt _
      rw [same,tick,dif_neg hn] at z
      omega
    constructor
    · rw [e i hi]
      exact Nat.div_mul_le_self _ _
    · rw [same,e (i+1) next]
      exact (progress i (i+1) (Nat.lt_succ_self _) next).trans
        ((Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)).le

variable {X : Type} [Fintype X] [Nonempty X]
def target (pass : ℕ → ℕ → X → Bool) (f : Fin P → Fin W) (i : ℕ) (x : X) :=
  if tick f i = tick f (i+1) then pass i (tick f i) x else true

theorem target_bound (pass : ℕ → ℕ → X → Bool)
    (best : ℕ → ℝ) (nn : ∀ i, 0 ≤ best i)
    (low : ∑ i ∈ range P, best i ≤ (P:ℝ)/8) (few : 256*W ≤ P)
    (mass : ∀ i, i < P → ∀ w, w < W → density (pass i w) ≤ 7/8 + best i/8)
    (f : Fin P → Fin W) (mono : Monotone f) :
    ∑ i ∈ range P, density (target pass f i) ≤ (9/10:ℝ)*P := by
  have per (i : ℕ) (hi : i ∈ range P) :
      density (target pass f i) ≤ 7/8+best i/8+((tick f (i+1):ℝ)-tick f i) := by
    have iw : tick f i < W := by rw [tick,dif_pos (mem_range.mp hi)]; exact Fin.isLt _
    by_cases e : tick f i = tick f (i+1)
    · have z : target pass f i = pass i (tick f i) := by funext; simp [target,e]
      rw [z]
      have q := mass i (mem_range.mp hi) _ iw
      rw [← e, sub_self,add_zero]
      exact q
    · have z : target pass f i = fun _ => true := by funext; simp [target,e]
      have g : tick f i + 1 ≤ tick f (i+1) := lt_of_le_of_ne (tick_mono mono i) e
      have gr : (tick f i:ℝ)+1 ≤ tick f (i+1) := by exact_mod_cast g
      have pr : (Fintype.card X:ℝ) ≠ 0 := by positivity
      rw [z,density_card]
      simp [pr]
      linarith [nn i]
  have s := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib, sum_const,card_range,nsmul_eq_mul] at s
  simp_rw [div_eq_mul_inv,← sum_mul] at s
  have fw : 256*(W:ℝ) ≤ P := by exact_mod_cast few
  linarith [jump_total f,Nat.cast_nonneg (α:=ℝ) P]
end
end SharpFlow.Inner
