import T2.PathGenerator
namespace FinalT2.Path
open Real
noncomputable section

def rise : ℝ := ((2:ℝ)^24+1) / 2^24
def S (s : ℕ) := rise ^ initialJ s
def limit (s : ℕ) := 2^25*(s.log2+1)

theorem doubling : 2 ≤ rise^(2^25) := by
  have e : rise = 1+1/(2:ℝ)^24 := by unfold rise; norm_num
  rw [e]
  apply le_trans _ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/2^24) _)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  norm_num

theorem beyond (s : ℕ) : (s:ℝ) < rise ^ limit s := by
  rw [limit,pow_mul]
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_log2_self)
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) doubling _)

theorem feasible_iff (s j : ℕ) :
    (4*(2^24+1)^j ≤ s*(2^24)^j) ↔ rise^j ≤ s/4 := by
  rw [rise,div_pow,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (4:ℝ)]
  norm_cast

theorem budget (s : ℕ) (hs : 4 ≤ s) :
    initialJ s < limit s ∧ (s:ℝ)/6 < S s ∧ S s ≤ s/4 ∧
      ∀ j, rise^j ≤ s/4 → j ≤ initialJ s := by
  let f := fun j => 4*(2^24+1)^j ≤ s*(2^24)^j
  have h : f (initialJ s) := Nat.findGreatest_spec (Nat.zero_le (limit s))
    (by simp [f,hs] : f 0)
  have ok : S s ≤ s/4 := (feasible_iff s _).mp h
  have mono : 1 ≤ rise := by norm_num [rise]
  have large (j : ℕ) (u : rise^j ≤ s/4) : j < limit s := by
    by_contra! b
    have e := (beyond s).trans_le (pow_le_pow_right₀ mono b)
    linarith [Nat.cast_nonneg (α:=ℝ) s]
  have lim := large _ ok
  have best (j : ℕ) (hj : rise^j ≤ s/4) : j ≤ initialJ s :=
    Nat.le_findGreatest (large j hj).le ((feasible_iff s _).mpr hj)
  have v : (s:ℝ)/4 < rise^(initialJ s+1) :=
    lt_of_not_ge (fun t => Nat.not_succ_le_self _ (best _ t))
  rw [pow_succ] at v
  have hi : rise ≤ 3/2 := by norm_num [rise]
  have pos : 0 ≤ rise^(initialJ s) := pow_nonneg (by linarith) _
  exact ⟨lim,by unfold S; linarith [mul_le_mul_of_nonneg_left hi pos],ok,best⟩

theorem parameter (s : ℕ) (hs : 4 ≤ s) (two : 2 ∣ s) :
    0 < 1/S s ∧ 1/S s ≤ 1 ∧ 2 ≤ ((s/2:ℕ):ℝ)*(1/S s) := by
  have ge : 1 ≤ S s := one_le_pow₀ (by norm_num [rise])
  have pos : 0 < S s := by linarith
  have fit := (budget s hs).2.2.1
  have cast : ((s/2:ℕ):ℝ)*2 = s := by exact_mod_cast Nat.div_mul_cancel two
  refine ⟨by positivity,(div_le_one pos).mpr ge,?_⟩
  rw [←mul_div_assoc,mul_one,le_div_iff₀ pos]
  linarith

#print axioms budget
#print axioms parameter
end
end FinalT2.Path

