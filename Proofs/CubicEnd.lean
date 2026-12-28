import CubicCost
import CubicRun
namespace FlowShop.Cubic
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {s : Shop} {ω M : ℝ}

def durationBound (s : Shop) (_o : Oracle ω M) :=
  1721 * ((s.n*s.m:ℕ):ℝ)^3 +
    oracleFactor ω M * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ)

theorem separate (s : Shop) (o : Oracle ω M) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    ((expenses s o + (output s o).2 : ℕ):ℝ) ≤ durationBound s o := by
  rw [same_output,(finish s o).2,Nat.cast_add]
  refine add_le_add ?_ (oracle_total s hn o lo hi hm)
  exact_mod_cast expenses_cubic s o hn

theorem total (s : Shop) (o : Oracle ω M) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    ((expenses s o + (output s o).2 : ℕ):ℝ) ≤
      (1721 + oracleFactor ω M) * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  apply (separate s o hn lo hi hm).trans
  rw [durationBound,add_mul]
  have hN : (1:ℝ) ≤ ((s.n*s.m:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ s.n*s.m from Nat.mul_pos hn s.pos)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

theorem final_times (s : Shop) (o : Oracle ω M) :
    answers (selected (valid_output s o)) = starts s o := by
  have transport {a b : Op s → ℕ} (e : a=b)
      (ha : (build s).Certificate a) (hb : (build s).Certificate b) :
      answers (selected ha) = answers (selected hb) := by
    subst b; rfl
  exact (transport (congrArg Prod.fst (same_output s o)) _ (certified s o)).trans (direct s o).1

/-- Same output schedule and guarantee for every benchmark, now with
    the cubic non-oracle count stated separately. -/
theorem scheduling (s : Shop) (o : Oracle ω M) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    let t := (output s o).1
    let a := answers (selected (valid_output s o))
    let b := ∑ q ∈ frames t, cost s q
    let bill := expenses s o + (output s o).2
    Compose.Schedule s.p a s.m s.n b ∧
    RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
    b ≤ min (heights s).card (1+Nat.clog 2 (r s+1)) * (120*coeffBound) * B s ∧
    (∀ x U, RealTimes.Rectangular s.p x s.m s.n U → 0 ≤ U → ThreeBounds s b U) ∧
    expenses s o ≤ 1721*(s.n*s.m)^3 ∧
    (bill:ℝ) ≤ (1721 + oracleFactor ω M) * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  intro t a b bill
  have eq : b = limit s o := by unfold b t limit;rw [same_output,(finish s o).1]
  have start_eq : a = starts s o := final_times s o
  rw [eq,start_eq,←clog_eq]
  obtain ⟨p,q,h,approx,_⟩ := one_run s o hn lo hi hm
  exact ⟨p,q,h,approx,expenses_cubic s o hn,total s o hn lo hi hm⟩

end
end FlowShop.Cubic

