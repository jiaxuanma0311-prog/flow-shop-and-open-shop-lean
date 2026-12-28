import RunFlowWork

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


open FlowShop
variable {ω M : ℝ}

def starts (s : Shop) (o : Oracle ω M) := answers (palette s o)

def limit (s : Shop) (o : Oracle ω M) :=
  ∑ q ∈ frames (resultClock s o), cost s q

def work (s : Shop) (o : Oracle ω M) :=
  internal s o + ∑ l, charges s o l

theorem time (s : Shop) (o : Oracle ω M) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    (work s o:ℝ) ≤ (1321 + oracleFactor ω M) * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  have hN : (1:ℝ) ≤ ((s.n*s.m:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ s.n*s.m from Nat.mul_pos hn s.pos)
  have h4 : ((s.n*s.m:ℕ):ℝ)^4 ≤ ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  rw [work,Nat.cast_add,add_mul]
  apply add_le_add _ (oracle_total s hn o lo hi hm)
  exact le_trans (by exact_mod_cast internal_bound s o hn :
    (internal s o:ℝ) ≤ 1321 * ((s.n*s.m:ℕ):ℝ)^4)
    (mul_le_mul_of_nonneg_left h4 (by norm_num))

/-- The same oracle response provides the signs used in the
    scheduling proof and the charge included in the total. -/
theorem same_call (s : Shop) (o : Oracle ω M) (l : Round s) :
    let L := l.val+1
    let t := clock s o l
    ((build s).flags (finalSigns s o) L, charges s o l) =
      o.solve _ _ (fun r j => (cell s l t r j).1) := by
  intro L t
  have h : (fun r j => (cell s l t r j).1) = mat L t := by
    funext r j
    exact (exact_cell s l t r j).1
  rw [h,calls_agree s o L (Nat.succ_pos _) l.isLt]
  rfl

/-- Theorem 1 in the arithmetic/comparison model. The oracle
    encapsulates the external vector balancing theorem with its
    per-matrix running time. All input processing times are natural
    numbers; the benchmark schedule may use real starts. -/
theorem one_run (s : Shop) (o : Oracle ω M) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    Compose.Schedule s.p (starts s o) s.m s.n (limit s o) ∧
    RealTimes.Rectangular s.p (fun i j => starts s o i j) s.m s.n (limit s o) ∧
    limit s o ≤ factor s * B s ∧
    (∀ x U, RealTimes.Rectangular s.p x s.m s.n U → 0 ≤ U → ThreeBounds s (limit s o) U) ∧
    (work s o:ℝ) ≤ (1321 + oracleFactor ω M) * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  have feasible : Compose.Schedule s.p (starts s o) s.m s.n (limit s o) := by
    rw [starts,answers_eq]
    exact schedule (certificate s o) (palette s o)
  have total : limit s o ≤ factor s * B s := makespan (certificate s o)
  exact ⟨feasible,real_feasible feasible,total,fun _ _ => three total,time s o hn lo hi hm⟩

end
end FlowShop.RunFlow

