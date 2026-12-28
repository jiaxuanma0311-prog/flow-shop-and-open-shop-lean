import OuterDelay
namespace SharpFlow.Routes
open FlowShop FlowShop.Compose
variable {m n P : ℕ} (r : Routes m n P)

theorem common_scale {b : ℕ} (hm : m ≤ 2^(b*P)) :
    ∀ g ∈ ({height r.matrix m n, Nat.log 2 (variation r.matrix m n + 2),
      Nat.log 2 m} : Finset ℕ), P ≤ g ∧ g+1 ≤ (b+2)*P := by
  obtain ⟨u,v,w,x,y⟩ := r.parameter_bounds hm
  have := r.hp
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rw [Nat.add_mul]
  omega

/-- Separate the cases with a single threshold and any of the three
    parameters. The no-case premise is a local density bound on the
    letters excluded by this schedule, not an optimal makespan bound. -/
theorem classify {g b p d C : ℕ} (big : 512 ≤ P)
    (hm : m ≤ 2^(b*P)) (param : g ∈ ({height r.matrix m n,
      Nat.log 2 (variation r.matrix m n + 2), Nat.log 2 m} : Finset ℕ))
    {s : Grid} (out : Schedule r.matrix s m n C)
    (approx : ∀ u T, Schedule r.matrix u m n T →
      (5*(b+2)*(4*d*512^2))*C ≤ p*(g+1)*T)
    {yes : Prop} (complete : yes → Nonempty (Layout r))
    {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] (step : X → Z → X)
    (mix : Walk.Mixing (Walk.transition step) (1/32))
    (noCase : ¬yes → ∃ l : Lines r step, ∀ i, i < P → 1/4 ≤ freq
      (l.misses s (p*(P/256)^2*volume m n P) (4*d) i)) :
    yes ↔ (4*d*512^2)*C ≤ p*P^3*volume m n P := by
  constructor
  · intro sat
    obtain ⟨z⟩ := complete sat
    obtain ⟨u,hu,le⟩ := z.complete
    have up := (r.common_scale hm g param).2
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 5*(b+2))
    calc
      _ = (5*(b+2)*(4*d*512^2))*C := by rw [← Nat.mul_assoc]
      _ ≤ _ := approx u _ hu
      _ ≤ p*((b+2)*P)*(5*P^2*volume m n P) := Nat.mul_le_mul (Nat.mul_le_mul_left _ up) le
      _ = _ := by ring
  · intro accepted
    by_contra no
    obtain ⟨l,blocked⟩ := noCase no
    exact (Nat.not_lt_of_ge accepted) (l.threshold out mix big blocked)
end SharpFlow.Routes
