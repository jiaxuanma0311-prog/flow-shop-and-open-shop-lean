import Mathlib.Tactic

/-! Lexicographic synchronization in Section 5.3.
    The inverse map sends a local vector to its sole global round.
    The forward (skipping) rule is represented by the graph `Occurs`. -/

namespace JS.BoolSys

noncomputable section
abbrev F := ZMod 2
abbrev Digits (p B : ℕ) := Fin p → Fin B
variable {p B : ℕ}

/-- In this indexing the local candidate count is exactly B^p, even when
    two vectors give the same answers. -/
def enumerate (p B : ℕ) : Fin (B^p) ≃o Lex (Digits p B) :=
  Fintype.orderIsoFinOfCardEq _ (by
    rw [← Fintype.card_congr (toLex : Digits p B ≃ Lex (Digits p B))]
    simp [Digits, Fintype.card_fun])

def vec (p B : ℕ) (a : Fin (B^p)) : Digits p B := ofLex (enumerate p B a)

abbrev Shift (p B : ℕ) := Fin p → Digits p (B+1) → F

def Triangular (s : Shift p B) : Prop :=
  ∀ i x x', (∀ j < i, x j = x' j) → s i x = s i x'

def Occurs (s : Shift p B) (y : Digits p B) (x : Digits p (B+1)) : Prop :=
  ∀ i, (x i).val = (y i).val + (s i x).val

def step (s : Shift p B) (y : Digits p B) (i : Fin p)
    (earlier : ∀ j : Fin p, j < i → Fin (B+1)) : Fin (B+1) :=
  let x : Digits p (B+1) := fun j => if h : j < i then earlier j h else 0
  ⟨(y i).val + (s i x).val, by
    have h := (s i x).val_lt
    have hy := (y i).isLt
    omega⟩

def liftVec (s : Shift p B) (y : Digits p B) : Digits p (B+1) :=
  wellFounded_lt.fix (C := fun _ : Fin p => Fin (B+1)) (step s y)

theorem liftVec_spec {s : Shift p B} (hs : Triangular s) (y : Digits p B) :
    Occurs s y (liftVec s y) := by
  intro i
  unfold liftVec
  rw [WellFounded.fix_eq]
  dsimp only [step]
  congr 1
  exact congrArg ZMod.val (hs _ _ _ (by intro j hj; simp [hj]))

theorem occurs_prefix {s : Shift p B} (hs : Triangular s)
    {y z : Digits p B} {x w : Digits p (B+1)}
    (hy : Occurs s y x) (hz : Occurs s z w) {i : Fin p}
    (h : ∀ j ≤ i, y j = z j) : x i = w i := by
  induction i using (wellFounded_lt (α := Fin p)).induction with
  | h i ih =>
    apply Fin.ext
    rw [hy i, hz i, h i le_rfl]
    rw [hs i x w (fun j hj => ih j hj (fun k hk => h k (le_trans hk hj.le)))]

theorem occurs_unique {s : Shift p B} (hs : Triangular s)
    (y : Digits p B) : ∃! x, Occurs s y x := by
  refine ⟨liftVec s y, liftVec_spec hs y, ?_⟩
  intro x hx
  exact funext fun _ => occurs_prefix hs hx (liftVec_spec hs y) (fun _ _ => rfl)

theorem occurs_local_unique {s : Shift p B} {x : Digits p (B+1)} {y z : Digits p B}
    (hy : Occurs s y x) (hz : Occurs s z x) : y = z := by
  funext i
  apply Fin.ext
  exact Nat.add_right_cancel ((hy i).symm.trans (hz i))

theorem occurs_lex {s : Shift p B} (hs : Triangular s)
    {y z : Digits p B} {x w : Digits p (B+1)}
    (hy : Occurs s y x) (hz : Occurs s z w) (h : toLex y < toLex z) :
    toLex x < toLex w := by
  obtain ⟨i, he, hl⟩ := h
  have he' : ∀ j < i, x j = w j :=
    fun j hj => occurs_prefix hs hy hz (fun k hk => he k (lt_of_le_of_lt hk hj))
  refine ⟨i, he', ?_⟩
  change (x i).val < (w i).val
  rw [hy i, hz i, hs i x w he']
  exact Nat.add_lt_add_right hl _

def roundOf (s : Shift p B) (a : Fin (B^p)) : Fin ((B+1)^p) :=
  (enumerate p (B+1)).symm (toLex (liftVec s (vec p B a)))

theorem roundOf_spec {s : Shift p B} (hs : Triangular s) (a : Fin (B^p)) :
    Occurs s (vec p B a) (vec p (B+1) (roundOf s a)) := by
  simp only [vec, roundOf, OrderIso.apply_symm_apply, ofLex_toLex]
  exact liftVec_spec hs _

theorem roundOf_strictMono {s : Shift p B} (hs : Triangular s) :
    StrictMono (roundOf s) := by
  intro a b hab
  apply (enumerate p (B+1)).symm.strictMono
  exact occurs_lex hs (liftVec_spec hs _) (liftVec_spec hs _) ((enumerate p B).strictMono hab)

theorem round_count {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hb : 0 < B)
    (h : 2 * (p : ℝ) ≤ η * B) :
    ((B : ℝ)+1)^p ≤ (1+η) * B^p := by
  have hb' : (0 : ℝ) < B := by exact_mod_cast hb
  have hp : (p : ℝ) / B ≤ η/2 := by
    rw [div_le_iff₀ hb']
    linarith
  have hexp : Real.exp ((p : ℝ) / B) ≤ 1+η := by
    apply (Real.exp_le_exp.mpr hp).trans
    apply (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η/2)]
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη')]
  calc
    ((B : ℝ)+1)^p = (1 / (B : ℝ) + 1)^p * B^p := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ Real.exp (1 / (B : ℝ))^p * B^p :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, mul_one_div]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)

theorem round_count_ceil {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hp : 0 < p)
    (hB : B = ⌈2 * (p : ℝ) / η⌉₊) :
    0 < B ∧ ((B : ℝ)+1)^p ≤ (1+η) * B^p := by
  subst B
  have hb : 0 < ⌈2 * (p : ℝ) / η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine ⟨hb, round_count hη hη' hb ?_⟩
  rw [mul_comm η]
  exact (div_le_iff₀ hη).mp (Nat.le_ceil _)

theorem occurs_parity {s : Shift p B} {y : Digits p B} {x : Digits p (B+1)}
    (h : Occurs s y x) (i : Fin p) :
    ((y i).val : F) = ((x i).val : F) + s i x := by
  rw [h i, Nat.cast_add, ZMod.natCast_zmod_val, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end
end JS.BoolSys


