import CubicEnd

/-!
Uniform upper bounds via the already implemented coloring algorithm.
The variant in the current paper has a separate verification of its
critical path, dyadic windows and displacements in the other modules.
-/
namespace CurrentUpper.Legacy
open Finset FlowShop FlowShop.Multiscale FlowShop.Compression
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow FlowShop.Cubic
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {ω M : ℝ}

/-- Data computed on an arbitrary nonnegative integer processing matrix. -/
def algorithm (o : Oracle ω M) (s : Shop) :
    (ℕ → ℕ → ℕ) × ℕ × ℕ :=
  (answers (selected (valid_output s o)),
    ∑ q ∈ frames (output s o).1, cost s q,
    expenses s o + (output s o).2)

def logTwo (u : ℝ) := Real.log u / Real.log 2
def approx : ℝ := 3*constFactor
def overhead (ω M : ℝ) := 1721 + oracleFactor ω M

theorem bounds_for_B (s : Shop) (hm : 2 ≤ s.m) (b : ℕ)
    (h : b ≤ min (heights s).card (1+Nat.clog 2 (r s+1)) * (120*coeffBound) * B s) :
    (b:ℝ) ≤ approx * logTwo s.m * B s ∧
    (b:ℝ) ≤ approx * min ((heights s).card:ℝ) (logTwo ((r s:ℝ)+2)) * B s := by
  let D := min (heights s).card (1+Nat.clog 2 (r s+1))
  have d : (b:ℝ) ≤ (D:ℝ)*constFactor*(B s:ℝ) := by
    unfold D constFactor
    exact_mod_cast h
  have grow (u : ℝ) (hu : (D:ℝ) ≤ 3*u) :
      (b:ℝ) ≤ approx * u * B s := by
    have hc : 0 ≤ constFactor := Nat.cast_nonneg _
    unfold approx
    have g := mul_le_mul_of_nonneg_right hu hc
    apply d.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  have ds : (D:ℝ) ≤ ((1+Nat.clog 2 (r s+1):ℕ):ℝ) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have dm := ds.trans (classes_log hm (show r s+1 ≤ s.m from (bounds s).2.1))
  have dr := ds.trans (classes_log (n:=r s+2) (by omega) (by omega))
  push_cast at dr
  constructor
  · apply grow
    simpa only [logTwo, mul_div_assoc] using dm
  · apply grow
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    apply le_min
    · have hh : (D:ℝ) ≤ (heights s).card := Nat.cast_le.mpr (min_le_left _ _)
      linarith [Nat.cast_nonneg (α:=ℝ) (heights s).card]
    · simpa only [logTwo, mul_div_assoc] using dr

/-- One fixed, oracle-parametrized algorithm for both numerical results.
    The cost bound is for the same output and the same charged run. -/
theorem upperStatements (o : Oracle ω M)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    ∀ s : Shop, 0 < s.n → 2 ≤ s.m →
    let out := algorithm o s
    let a := out.1
    let b := out.2.1
    let bill := out.2.2
    Compose.Schedule s.p a s.m s.n b ∧
    RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
    (b:ℝ) ≤ approx * logTwo s.m * B s ∧
    (b:ℝ) ≤ approx * min ((heights s).card:ℝ) (logTwo ((r s:ℝ)+2)) * B s ∧
    (∀ x U, RealTimes.Rectangular s.p x s.m s.n U → 0 ≤ U → ThreeBounds s b U) ∧
    (bill:ℝ) ≤ overhead ω M * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  intro s hn hs out a b bill
  obtain ⟨p,q,h,cmp,_,bound⟩ := scheduling s o hn lo hi hm
  have t := bounds_for_B s hs _ h
  exact ⟨p,q,t.1,t.2,cmp,bound⟩

end
end CurrentUpper.Legacy
