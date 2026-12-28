import RouteMaps

namespace SharpFlow.Tests
open Finset FlowShop FlowShop.Game
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 640

theorem toReal {m n C : ℕ} {p s : Grid} (h : Compose.Schedule p s m n C) :
    RealTimes.Rectangular p (fun i j => (s i j:ℝ)) m n C := by
  refine ⟨fun _ _ _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i j hi hj
    exact_mod_cast h.cap _ _ hi hj
  · intro i k j hi hk hj
    exact_mod_cast h.route _ _ _ hi hk hj
  · intro i j k hi hj hk x y
    exact_mod_cast h.mutex _ _ _ hi hj hk x y

variable {E X Y H S I J Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] [Fintype S] [Nonempty S]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
  (inner : Start G B × Ω → Z → Start G B × Ω)
  (outer : ∀ y, Base G B y × Paths (Start G B × Ω) Z t → U →
    Base G B y × Paths (Start G B × Ω) Z t)
  (f : Family (t+1) Ω)

/-- Both directions for the same matrix. The path bound and mixing
    estimates are inputs, as are the two alternatives about the encoded
    game. The time variables and benchmark are real. -/
theorem game_gap
    (imix : Walk.Mixing (Walk.transition inner) (1/32))
    (omix : ∀ y, letI : Nonempty (Incoming G y) := populated G y
      Walk.Mixing (Walk.transition (outer y)) (1/32))
    {p d : ℕ} (big : 512 ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (f.path e) p d f.size (t+1)) :
    let m := (selected G B (maps G B) inner outer f).count
    let n := Fintype.card (Job G B (Start G B) Ω Z U)
    let V := volume m n (t+1)
    let r := reduction G B (maps G B) inner outer f
    (∀ i, i < m → (∃! j, j < n ∧ 1 < r.matrix i j) ∧
      ∀ j, 1 ≤ r.matrix i j ∧ r.matrix i j ≤ (m^2+1)*m+1) ∧
    (∀ (left : X → I → ZMod (t+1)) (right : Y → J → ZMod (t+1)),
      (∀ x, Valid (B.C x) B.o (left x)) →
      (∀ e, left (G.left e) ∘ B.idx e = right (G.right e)) →
      ∃ s, RealTimes.Rectangular r.matrix s m n ((2*(t+1)-1)^2*V+m*n:ℕ) ∧
        (2*(t+1)-1)^2*V+m*n ≤ 5*(t+1)^2*V) ∧
    (G.Sound (1 / ((t+1:ℕ):ℝ)^2) → ∀ (s : ℕ → ℕ → ℝ) (C : ℝ),
      RealTimes.Rectangular r.matrix s m n C →
      ((p*(t+1)^3*V:ℕ):ℝ) < ((4*d*512^2:ℕ):ℝ)*C) := by
  intro m n V r
  refine ⟨r.restricted,?_,?_⟩
  · intro left right valid con
    obtain ⟨layout⟩ := completeness G B (maps G B) inner outer f left right valid con
    obtain ⟨s,run,le⟩ := layout.complete
    exact ⟨_,toReal run,le⟩
  · intro small s C run
    have pos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) r.hn
    have hm : 0 < m := pos.trans_le r.n_le
    have hc : 0 ≤ C := (add_nonneg (run.nonneg _ _ hm pos) (Nat.cast_nonneg _)).trans
      (run.cap _ _ hm pos)
    have z := soundness G B (maps G B) inner outer f small (maps_onto G B)
      imix omix big hp ratio bound (RealTimes.integral run)
    have w : ((p*(t+1)^3*V:ℕ):ℝ) < ((4*d*512^2:ℕ):ℝ)*⌊C⌋₊ := by exact_mod_cast z
    exact w.trans_le (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg _))

end
end SharpFlow.Tests
#print axioms SharpFlow.Tests.game_gap
#print axioms SharpFlow.Tests.jobs_standard
#print axioms SharpFlow.Choices.machine_bound
#print axioms SharpFlow.Routes.parameter_bounds

