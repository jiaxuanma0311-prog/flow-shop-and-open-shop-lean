import JointAllPaths
import JointMeasured
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample
open Joint.Table Joint.Kernel Finset Real
open scoped Classical
noncomputable section
variable {P b p d : ℕ} {hb : 2 ≤ b} {hp : 2 ≤ P}
    {R : Raw P (2^(D b P)) (Ω b P)}

/-- A single family over the same short seed for every level and every table.
The completion and read events are evaluated on the very same joint run. -/
def Claims (R : Raw P (2^(D b P)) (Ω b P)) : Prop :=
  ∀ e (he : e < P) (A : Finset (ℕ × ℕ)),
    (∀ z ∈ A, z.1 < 2^(D b P) ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P) →
    7*Fintype.card (Ω b P) ≤ 8*(univ.filter (fun w =>
      Window.Reads (R.family.path e w) A)).card →
    (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split) ∧
    ∀ k : Good A (R.family.path e) R.split,
      let a := (R.gen e he).sample A k.val
      1/2-(1/(P:ℝ))/4 ≤ a.poll.E Joint.Trace.done ∧
      1/20 ≤ ∑ z ∈ finite (Fin (2^(D b P))) (Window.lengthAt P e*P), a.F z

theorem Ready.claims (v : Ready hb hp R) : Claims R := by
  intro e he A rng pass
  have ht := fun z (h : z ∈ A) => (rng z h).2
  have pos : 0 < Window.lengthAt P e := by unfold Window.lengthAt; positivity
  refine ⟨many A _ R.split pass,?_⟩
  intro k
  obtain ⟨aligned⟩ := v.align e he A k.val
  let g := R.gen e he
  let run := g.trial A (R.family.path e) R.split pos ht (R.inserted e he) (v.short e he) k aligned
  exact ⟨g.exact_transfer A _ R.split pos ht (R.inserted e he) (v.close e he) k aligned,run.mass⟩

theorem joint_claims (hb : 2 ≤ b) (hp : 2 ≤ P) (large : 240*depthFactor (2^b) ≤ P)
    (graphs : Graphs b P) :
    ∃ R : Raw P (2^(D b P)) (Ω b P), Ready hb hp R ∧ Claims R ∧
      Fintype.card (Ω b P) ≤ 2^((1+2*depthFactor (2^b)+
        2*(depthFactor (2^b)+1)*(b+793+1000))*P) := by
  obtain ⟨R,h⟩ := make hb hp large graphs
  exact ⟨R,h,h.claims,by
    rw [seed_bits]
    exact Nat.pow_le_pow_right (by decide) (Seed.Existence.branch_linear _ _ _ hp)⟩

def CapacityInput (R : Raw P (2^(D b P)) (Ω b P)) (p d : ℕ) :=
  ∀ e (he : e < P) (A : Finset (ℕ × ℕ)),
    (∀ z ∈ A, z.1 < 2^(D b P) ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P) →
    let g := R.gen e he
    (A.card:ℝ) / (↑(2^(D b P):ℕ):ℝ) < Forest.cap g.c g.j →
    (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split) →
    ∃ E : Scales (fun k : Good A (R.family.path e) R.split => g.sample A k.val)
        (refLaw A (Forest.cap g.c g.j)), (p:ℝ)*6 ≤ d*exp (-(20*(E.limit+log 2)))

def Ready.estimates (v : Ready hb hp R) (entropy : CapacityInput R p d) :
    R.Estimates p d where
  short := v.short
  align := fun e he A _ k => Classical.choice (v.align e he A k)
  control := entropy

theorem Ready.as_paths (v : Ready hb hp R) (entropy : CapacityInput R p d)
    (pos : 0 < p) (ratio : 6*p ≤ d) (e : ℕ) (he : e < P) :
    Window.PathBound (R.family.path e) p d (2^(D b P)) P :=
  R.reading pos ratio (v.estimates entropy) e he
end
end SharpFlow.Advice.Eliminate.Traversal
