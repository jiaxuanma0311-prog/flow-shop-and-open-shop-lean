import UpperWeights
import UpperScan
import UpperBudget
import UpperCuts
namespace CurrentUpper.Greedy
open Finset FlowShop FlowShop.Multiscale FlowShop.Compression FlowShop.Whole
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {s : Shop} {k : ℕ}
variable (d : Cuts s k I)
def assign (j : ℕ) (i : I) := label (value d j (d.item i).job) (d.item i).lo

theorem small (j : ℕ) (i : I) :
    (assign d j i : ℝ) ≤ 2 * ∑ t ∈ sameJob d i, atScale (itemExponent d t) j := by
  have f := budget _ (value_bounds d j (d.item i).job) (d.item i).lo
  apply f.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change _ ≤ ∑ t ∈ univ.filter (fun t => (d.item t).job = (d.item i).job), Midpoint.w d j t
  rw [← value_sum d j (d.item i).job]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (left_valid d i))
    (fun t _ _ => (value_bounds d j _ t).1)

theorem ordered (j : ℕ) (i t : I) (same : (d.item i).job = (d.item t).job)
    (lt : (d.item i).lo < (d.item t).lo) : assign d j i ≤ assign d j t := by
  unfold assign
  rw [same]
  exact mono _ (value_bounds d j _) lt.le

theorem block (j a b : ℕ) :
    (∑ i, if (d.item i).job = a ∧ assign d j i = b then atScale (itemExponent d i) j
      else 0) ≤ 1 := by
  have z := mass _ (value_bounds d j a) b s.m
  have eq := collect d j a (fun l => label (value d j a) l = b)
  rw [eq] at z
  refine le_trans (le_of_eq ?_) z
  apply sum_congr rfl
  intro i _
  by_cases e : (d.item i).job = a
  · simp only [assign,e,Midpoint.w,itemExponent]
  · simp [e]

def plan (hk : 0 < k)
    (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k) :
    BlockPlan d (Fin s.n × Fin (168*k+1)) :=
  finite_plan_of_labels d (assign d) hk area
    (fun j _ => small d j) (fun j _ => ordered d j) (fun j _ => block d j)

theorem machine_bound (li : Balancer) (s : Shop) (hm : 2 ≤ s.m) :
    ∃ a b, Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * B s ∧
      ∀ x U, RealTimes.Rectangular s.p x s.m s.n U → 0 ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U := by
  have area (i : PositiveEntry s) :
      (∑ t ∈ sameJob (singles s) i, (2:ℝ)^itemExponent (singles s) t) ≤ 6*s.m := by
    have h : (∑ t ∈ sameJob (singles s) i, (2:ℕ)^itemExponent (singles s) t) ≤ 3*s.m :=
      single_area s i.val.2
    have hn := h.trans (Nat.mul_le_mul_right s.m (by decide : 3 ≤ 6))
    exact_mod_cast hn
  exact after_blocks li s hm (plan (singles s) s.pos area)

theorem parameter_bound [DecidableEq I] (li : Balancer) (hm : 2 ≤ s.m)
    (d : Cuts s k I) (hk : 0 < k) (km : k ≤ s.m)
    (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k) :
    ∃ a b, Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      ∀ U : ℝ, (B s:ℝ) ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((k:ℝ)+1)) * U :=
  from_preparation li (asPrepared d hk km (plan d hk area)) hm
/-- One and the same integral output satisfies all three quality
    estimates. No assumption on an interval cover or block plan remains.
    Balancer is a signing existence statement. -/
theorem simultaneous (li : Balancer) (s : Shop) (hm : 2 ≤ s.m) :
    ∃ a b, Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * B s ∧
      (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((r s:ℝ)+2)) * B s ∧
      ∀ x U, RealTimes.Rectangular s.p x s.m s.n U → 0 ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((r s:ℝ)+2)) * U := by
  have area (i : RunCuts.Piece s) :
      (∑ t ∈ sameJob (RunCuts.cuts s) i, (2:ℝ)^itemExponent (RunCuts.cuts s) t) ≤ 6*K s := by
    have h : (∑ t ∈ sameJob (RunCuts.cuts s) i, (2:ℕ)^itemExponent (RunCuts.cuts s) t) ≤ 6*K s :=
      RunCuts.nominal_area s ((RunCuts.cuts s).item i).job
    exact_mod_cast h
  obtain ⟨a,b,h,t,z⟩ := parameter_bound li hm (RunCuts.cuts s)
    (FlowShop.Compression.bounds s).1 (FlowShop.Compression.bounds s).2.1 area
  have k : (K s:ℝ)+1 = (r s:ℝ)+2 := by unfold K; push_cast; ring
  rw [k] at z
  exact ⟨a,b,h,t,(z _ le_rfl).1,(z _ le_rfl).2,
    fun _ _ hx hu => z _ (real_lower (s:=s) hx hu)⟩
end
end CurrentUpper.Greedy
