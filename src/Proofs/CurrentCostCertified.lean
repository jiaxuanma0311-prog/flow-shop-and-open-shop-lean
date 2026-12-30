import CurrentCostCompute
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

structure Answer where
  start : ℕ → ℕ → ℕ
  time : ℕ
  charged : ℕ

variable {ω M : ℝ} (o : Solver ω M)

section
variable {s : Shop} {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (d : Cuts s k I) (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
def compute : Answer :=
  let x := history o d hk area
  let u := data d hk area
  ⟨Output.starts d u x,Output.makespan d u x,fee o d hk area x⟩

theorem guarantee (km : k ≤ s.m) (hn : 0 < s.n) (hm : 2 ≤ s.m)
    (lo : 2 < ω) (hi : ω < 593/250) (hM : 0 ≤ M) :
    let a := compute o d hk area
    Compose.Schedule s.p a.start s.m s.n a.time ∧
    RealTimes.Rectangular s.p (fun i j => a.start i j) s.m s.n a.time ∧
    (∀ U : ℝ, (B s:ℝ) ≤ U →
        (a.time:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (a.time:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((k:ℝ)+1)) * U) ∧
    (a.charged:ℝ) ≤ factor ω M 322600 * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  obtain ⟨r,v,b⟩ := Output.computed d hk area o km hm (history_ok o d hk area km)
  exact ⟨r,v,b,fee_le o d hk area km hn lo hi hM _⟩

end

variable (s : Shop)
def machineRun := compute o (singles s) s.pos (singles_area s)
def parameterRun :=
  compute o (RunCuts.cuts s) (Compression.bounds s).1 (pieces_area s)

theorem theorem1 (hn : 0 < s.n) (hm : 2 ≤ s.m)
    (lo : 2 < ω) (hi : ω < 593/250) (hM : 0 ≤ M) :
    let a := machineRun o s
    Compose.Schedule s.p a.start s.m s.n a.time ∧
    RealTimes.Rectangular s.p (fun i j => a.start i j) s.m s.n a.time ∧
    (a.time:ℝ) ≤ 3721860 * Legacy.logTwo s.m * B s ∧
    (∀ y U, RealTimes.Rectangular s.p y s.m s.n U → 0 ≤ U →
        (a.time:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U) ∧
    (a.charged:ℝ) ≤ factor ω M 322600 * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  obtain ⟨p,t,z,c⟩ := guarantee o (singles s) s.pos (singles_area s)
    le_rfl hn hm lo hi hM
  exact ⟨p,t,(z _ le_rfl).1,fun _ _ hy hu => (z _ (real_lower (s:=s) hy hu)).1,c⟩

theorem corollary1 (hn : 0 < s.n) (hm : 2 ≤ s.m)
    (lo : 2 < ω) (hi : ω < 593/250) (hM : 0 ≤ M) :
    let a := parameterRun o s
    Compose.Schedule s.p a.start s.m s.n a.time ∧
    RealTimes.Rectangular s.p (fun i j => a.start i j) s.m s.n a.time ∧
    (a.time:ℝ) ≤ 3721860 * Legacy.logTwo s.m * B s ∧
    (a.time:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((r s:ℝ)+2)) * B s ∧
    (∀ y U, RealTimes.Rectangular s.p y s.m s.n U → 0 ≤ U →
        (a.time:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (a.time:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((r s:ℝ)+2)) * U) ∧
    (a.charged:ℝ) ≤ factor ω M 322600 * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  obtain ⟨p,t,z,c⟩ := guarantee o (RunCuts.cuts s) (Compression.bounds s).1 (pieces_area s)
    (Compression.bounds s).2.1 hn hm lo hi hM
  have k : (K s:ℝ)+1 = (r s:ℝ)+2 := by unfold K; push_cast; ring
  rw [k] at z
  exact ⟨p,t,(z _ le_rfl).1,(z _ le_rfl).2,fun _ _ hy hu => z _ (real_lower (s:=s) hy hu),c⟩

end
end CurrentUpper.Charged

#print axioms CurrentUpper.Charged.theorem1
#print axioms CurrentUpper.Charged.corollary1

