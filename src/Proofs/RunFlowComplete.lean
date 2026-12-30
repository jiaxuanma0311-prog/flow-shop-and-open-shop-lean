import RunFlowOrder
import RunFlowTrace

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


open FlowShop
variable {ω M : ℝ}

/-- The direct simulation gives every call argument: before call
    H-l the current times are precisely the vector used by that
    level's group scan. -/
theorem stage (s : Shop) (o : Oracle ω M) (l : Round s) :
    (simulate s o ((build s).H-(l.val+1))).1 = clock s o l := by
  have t := (trace s o _ (Nat.sub_le _ (l.val+1))).1
  rw [Nat.sub_sub_self l.isLt] at t
  exact t

theorem execution (s : Shop) (o : Oracle ω M) (l : Round s) :
    let time := (simulate s o ((build s).H-(l.val+1))).1
    (sorted time).1 = List.ofFn (Greedy.enumeration (key time)) ∧
    (∀ r, tested (l.val+1) time r ↔ r ∈ live (l.val+1) time) ∧
    (∀ x u k i, (sorted time).1[i]? = some u → (build s).expn u = k →
      groupIndex (l.val+1) time x k i = ((build s).rows (l.val+1) (key time) x u).val) ∧
    ((build s).flags (finalSigns s o) (l.val+1), charges s o l) =
      o.solve _ _ (fun r j => (cell s l time r j).1) := by
  rw [stage]
  exact ⟨(exact_sort _).1, test_rows _ _, group_match _ _, same_call s o l⟩

/-- All conclusions use the same current-time simulation. The
    external costs are accumulated by that loop; internal counts
    are arithmetic/comparison charges as detailed in RunFlowWork. -/
theorem theorem_one (s : Shop) (o : Oracle ω M) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M) :
    let t := (last s o).1
    let a := answers (selected (certified s o))
    let b := ∑ q ∈ frames t, cost s q
    let bill := internal s o + (last s o).2
    Compose.Schedule s.p a s.m s.n b ∧
    RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
    b ≤ min (heights s).card (1+Nat.clog 2 (r s+1)) * (120*coeffBound) * B s ∧
    (∀ x U, RealTimes.Rectangular s.p x s.m s.n U → 0 ≤ U → ThreeBounds s b U) ∧
    (bill:ℝ) ≤ (1321 + oracleFactor ω M) * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  intro t a b bill
  have eq : b = limit s o := by unfold b t limit;rw [(finish s o).1]
  have start_eq : a = starts s o := (direct s o).1
  have fee_eq : bill = work s o := (direct s o).2
  rw [eq,start_eq,fee_eq,←clog_eq]
  exact one_run s o hn lo hi hm

end
end FlowShop.RunFlow

