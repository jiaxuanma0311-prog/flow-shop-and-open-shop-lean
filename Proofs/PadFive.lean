import PadManuscript
import TailParamsExplicit
import TailParamsOpenSparse
import CurrentCostMaterial

namespace SharpFlow.Paper
open FlowShop FlowShop.Compression FlowShop.Whole FlowShop.Multiscale
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers CurrentUpper CurrentUpper.Charged
open SharpFlow.Advice.Eliminate SharpFlow.Advice.Eliminate.Wiring
open SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.Game.Projection.Bundle.Apply
open Literature
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8400

variable {D NP : Class} {m : Native D} {ω M : ℝ}

/-- A schedule in the ordinary sense, with integer starts. Its cost is
    counted in elementary operations as in the two upper bounds. -/
def Upper (run : Shop → Answer) (rate : Shop → ℝ) (C : ℝ) :=
  ∀ s : Shop, 0 < s.n → 2 ≤ s.m →
    let a := run s
    Compose.Schedule s.p a.start s.m s.n a.time ∧
    RealTimes.Rectangular s.p (fun i j => a.start i j) s.m s.n a.time ∧
    (a.time:ℝ) ≤ 3721860 * rate s * B s ∧
    (∀ y U, RealTimes.Rectangular s.p y s.m s.n U → 0 ≤ U →
        (a.time:ℝ) ≤ 3721860 * rate s * U) ∧
    (a.charged:ℝ) ≤ C * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ)

def paramRate (s : Shop) :=
  min ((heights s).card:ℝ) (Legacy.logTwo ((r s:ℝ)+2))

theorem algorithms (li : Solver ω M) (lo : 2 < ω) (hi : ω < 593/250) (pos : 0 ≤ M) :
    Upper (machineRun li) (fun s => Legacy.logTwo s.m) (factor ω M 322600) ∧
    Upper (parameterRun li) paramRate (factor ω M 322600) := by
  refine ⟨fun s hn hm => theorem1 li s hn hm lo hi pos,fun s hn hm => ?_⟩
  obtain ⟨good,actual,_,refined,ratio,cost⟩ := corollary1 li s hn hm lo hi pos
  exact ⟨good,actual,refined,fun y U run hu => (ratio y U run hu).2,cost⟩

def OpenGap (m : Native D) (NP : Class) :=
  ∀ L ∈ NP, ∃ f, m.poly f ∧ ∀ x, ∃ (d : ℕ) (Q : Array2 d),
    FiniteBalanced Q ∧ f (bits x) = codeDense (rows Q) ∧
      (L x → Current.Opt Q 6) ∧ (¬L x → Current.Opt Q 8)

def OpenRatio (m : Native D) :=
  ∀ ρ : ℝ, 1 ≤ ρ → ρ < 4/3 → ¬∃ g, m.poly g ∧ Threshold.OpenShop.PositiveApprox ρ g

theorem open_shop (hard : ThreeSAT m.standard NP) (incl : D ⊆ NP) (sep : D ≠ NP) :
    OpenGap m NP ∧ OpenRatio m :=
  ⟨native_hard (m:=m) hard, fun _ low small =>
    Threshold.OpenShop.native_positive_ratio hard incl sep low small⟩

/-- The first two fields are the two algorithms. The lower-bound field
    uses one constant simultaneously for m, h, and log₂(r+2). The final
    two fields state both conclusions of the open shop theorem. -/
structure Results (li : Solver ω M) (m : Native D) (NP : Class) : Prop where
  theorem1 : Upper (machineRun li) (fun s => Legacy.logTwo s.m) (factor ω M 322600)
  corollary1 : Upper (parameterRun li) paramRate (factor ω M 322600)
  theorem2_corollary2 : Threshold.Explicit m
  theorem3_gap : OpenGap m NP
  theorem3_ratio : OpenRatio m

theorem combine (li : Solver ω M) (lo : 2 < ω) (hi : ω < 593/250) (pos : 0 ≤ M)
    (hard : ThreeSAT m.standard NP) (incl : D ⊆ NP) (sep : D ≠ NP)
    (lower : Threshold.Explicit m) : Results li m NP := by
  obtain ⟨a,b⟩ := algorithms li lo hi pos
  obtain ⟨c,d⟩ := open_shop (m:=m) hard incl sep
  exact ⟨a,b,lower,c,d⟩

end
end SharpFlow.Paper
