import JointCoarseBound
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Records Joint.Endpoints Joint.Orders
open scoped Classical
noncomputable section
variable {P i : ℕ} {B : ℝ} {hp : 2 ≤ P} {R : Raw P (2^(D 26 P)) (Ω 26 P)}

def Grouping (R : Raw P (2^(D 26 P)) (Ω 26 P)) (B : ℝ) :=
  ∀ e (he : e < P) (A : Finset (ℕ × ℕ)),
    (∀ z ∈ A, z.1 < 2^(D 26 P) ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P) →
    let g := R.gen e he
    (A.card:ℝ) / (↑(2^(D 26 P):ℕ):ℝ) < Forest.cap g.c g.j →
    ∀ k : Good A (R.family.path e) R.split,
      let a := g.sample A k.val
      ∀ small : g.c.β ≤ 1/4, (∑ z, Occupancy.charge a z) ≤
        B + J a small θ (scale a (rounds g.c.β P))

theorem Ready.one (v : Ready (by decide : 2 ≤ 26) hp R)
    (large : 240*depthFactor (2^26) ≤ P) (big : Orders.threshold 26 ≤ P)
    (single : Grouping R B) : Comparisons R B 100 := by
  apply v.orders big
  intro e he A ha g short k
  have sm : g.c.β ≤ 1/4 := by
    have b : g.c.β = β := by unfold g;rw [v.cfg];rfl
    rw [b]; norm_num [β]
  exact ⟨sm,single e he A ha short k sm,v.coarse_bound large e he A k.val⟩

def PotentialAt (i : ℕ) (B : ℝ) :=
  ∀ R : Raw (i+2) (2^(D 26 (i+2))) (Domain i),
    Ready (by decide : 2 ≤ 26) (Nat.le_add_left 2 i) R → Grouping R B

theorem local_of_potential (large : 240*depthFactor (2^26) ≤ i+2)
    (big : Orders.threshold 26 ≤ i+2) (single : PotentialAt i B) : LocalBounds i B 100 :=
  fun R v _ => v.one large big (single R v)
end
end SharpFlow.Advice.Eliminate.Traversal
