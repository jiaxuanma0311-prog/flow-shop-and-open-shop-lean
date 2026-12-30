import T2.PathBudget
import T2.PathRead

namespace FinalT2.Path.Reference
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint Finset Real
noncomputable section
def β : ℝ := 1/2^25
def rate (j : ℕ) := 1/(rise^j)
theorem gain : rise = 1+2*β := by norm_num [rise,β]

theorem rate_pos (j : ℕ) : 0 < rate j := by unfold rate rise; positivity
theorem rate_le (j : ℕ) : rate j ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num [rise])) |>.trans
    (by norm_num)
theorem rate_lt (j : ℕ) : rate (j+1) < 1 := by
  rw [rate,div_lt_one (by unfold rise; positivity)]
  exact one_lt_pow₀ (by norm_num [rise]) (by omega)
theorem rate_rule (j : ℕ) : rate j = (1+2*β)*rate (j+1) := by
  rw [rate,rate,← gain,pow_succ]
  have p : 0 < rise := by norm_num [rise]
  field_simp

theorem geom_succ (p : ℝ) (n : ℕ) :
    geomAtom p (n+1) = (1-p)*geomAtom p n := by unfold geomAtom; rw [pow_succ];ring

theorem law (j n : ℕ) :
    1/2*geomAtom (rate j) n + (1/2-β)*geomAtom (rate (j+1)) n +
      β*together (geomAtom (rate j)) (geomAtom (rate (j+1))) n =
        geomAtom (rate (j+1)) n := by
  have e := rate_rule j
  induction n with
  | zero =>
    simp [geomAtom,together]
    linarith
  | succ n ih =>
    rw [geom_succ,geom_succ,together_step]
    linear_combination (1-rate j) * ih - (geomAtom (rate (j+1)) n /2)*e

abbrev Fork (n : ℕ) := Unit ⊕ Unit ⊕ Fin n
def weight (j n : ℕ) : Fork n → ℝ
  | .inl _ => 1/2*geomAtom (rate j) n
  | .inr (.inl _) => (1/2-β)*geomAtom (rate (j+1)) n
  | .inr (.inr i) => β*(geomAtom (rate j) i.val * geomAtom (rate (j+1)) (n-1-i.val))

theorem fork_total (j n : ℕ) :
    ∑ i, weight j n i = geomAtom (rate (j+1)) n := by
  simp only [Fork,Fintype.sum_sum_type,weight,Fintype.sum_unique]
  rw [←mul_sum,←add_assoc]
  simpa only [together, ← Fin.sum_univ_eq_sum_range] using law j n

theorem geom_nn (j n : ℕ) : 0 ≤ geomAtom (rate j) n :=
  mul_nonneg (rate_pos j).le (pow_nonneg (sub_nonneg.mpr (rate_le j)) _)
theorem geom_pos (j n : ℕ) : 0 < geomAtom (rate (j+1)) n :=
  mul_pos (rate_pos _) (pow_pos (sub_pos.mpr (rate_lt j)) _)

theorem weight_nn (j n : ℕ) (i : Fork n) : 0 ≤ weight j n i := by
  rcases i with _|_|a
  · exact mul_nonneg (by norm_num) (geom_nn _ _)
  · exact mul_nonneg (by norm_num [β]) (geom_nn _ _)
  · exact mul_nonneg (by norm_num [β]) (mul_nonneg (geom_nn _ _) (geom_nn _ _))

def branches (j n : ℕ) : Law (Fork n) where
  Ω := Fork n
  fin := inferInstance
  w i := weight j n i / geomAtom (rate (j+1)) n
  nn i := div_nonneg (weight_nn _ _ _) (geom_nn _ _)
  one := by simp only [div_eq_mul_inv,←sum_mul,fork_total,mul_inv_cancel₀ (geom_pos j n).ne']
  read := id

theorem history_mass (j n : ℕ) (i : Fork n) :
    geomAtom (rate (j+1)) n * (branches j n).w i = weight j n i := by
  simp only [branches]
  rw [mul_div_cancel₀ _ (geom_pos j n).ne']

variable {T : ℕ}
abbrev Story (T : ℕ) := Trace ℕ T
abbrev Reader (T : ℕ) := ℕ → Clock T → Law (Story T)

def split (j : ℕ) (left right : Reader T) : Reader T := fun n t =>
  (branches j n).bind fun
    | .inl _ => left n t
    | .inr (.inl _) => right n t
    | .inr (.inr i) => Trace.seq (left i.val t) (right (n-1-i.val))

def tilt (p : Law (Story T)) (η : ℝ) (l : 0 ≤ η) (h : η ≤ 1) : Law (Story T) where
  Ω := p.Ω × Bool
  fin := inferInstance
  w := tilted p.w (fun i => (p.read i).out) η
  nn := tilt_nonneg p.nn p.norm l h
  one := (hasSum_fintype _).unique (tilt_total p.nn p.norm η)
  read z := p.read z.1

structure Parameters where
  η : ℝ
  lo : 0 ≤ η
  hi : η ≤ 1
  ε : ℝ
  nn : 0 ≤ ε
  cap : ε ≤ 1

def correct (c : Parameters) (t : Clock T) (overflow : Bool) (p : Law (Story T)) :=
  let r := tilt p c.η c.lo c.hi
  if overflow then r.map (Trace.erase t)
  else r.trim Trace.out (Trace.erase t) c.ε c.nn c.cap

theorem correct_good (c : Parameters) {t : Clock T} (overflow : Bool)
    (p : Law (Story T)) {step : ℕ → Clock T → Clock T}
    (h : Trace.ValidLaw step t p) :
    Trace.ValidLaw step t (correct c t overflow p) := by
  cases overflow
  · rintro ⟨⟨i,b⟩,d⟩
    cases d
    · exact h i
    · exact (h i).reset
  · rintro ⟨i,b⟩
    exact (h i).reset

#print axioms law
#print axioms history_mass
#print axioms correct_good
end
end FinalT2.Path.Reference

