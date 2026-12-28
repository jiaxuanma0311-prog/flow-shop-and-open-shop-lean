import JointAppendix
import EliminateSize
import RouteScale

namespace SharpFlow.Advice.Eliminate
open FlowShop FlowShop.Game SharpFlow.Tests
noncomputable section
set_option synthInstance.maxSize 1700

inductive Parameter where
 | logMachines
 | heights
 | logVariation
def Parameter.value (u : Parameter) (p : Grid) (m n : ℕ) : ℕ :=
  match u with
  | .logMachines => Nat.log 2 m
  | .heights => height p m n
  | .logVariation => Nat.log 2 (variation p m n + 2)

def Restricted (p : Grid) (m n : ℕ) :=
  ∀ i, i < m → (∃! j, j < n ∧ 1 < p i j) ∧
    ∀ j, j < n → 1 ≤ p i j ∧ p i j ≤ (m^2+1)*m+1

/-- The same solver for all sizes. The accuracy premise is needed
only on the restricted family, above an arbitrary parameter threshold. -/
structure Solver (u : Parameter) (p d bound threshold : ℕ) where
  out : ℕ → ℕ → Grid → Grid
  cost : ℕ → ℕ → Grid → ℕ
  feasible : ∀ m n a, 2 ≤ n → n ≤ m → Restricted a m n →
    Compose.Schedule a (out m n a) m n (cost m n a)
  approx : ∀ m n a, 2 ≤ n → n ≤ m → Restricted a m n → threshold ≤ u.value a m n →
    ∀ s L, Compose.Schedule a s m n L →
      5*(bound+4+2)*(4*d*512^2)*cost m n a ≤ p*(u.value a m n + 1)*L

variable {E X Y H S I J Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
  (inner : Start G B × Ω → Z → Start G B × Ω)
  (outer : ∀ y, Base G B y × Paths (Start G B × Ω) Z t → U →
    Base G B y × Paths (Start G B × Ω) Z t)
  (f : Tests.Family (t+1) Ω)

def FamilyData {P : ℕ} (f : Tests.Family P Ω) (p d : ℕ) : Prop :=
  ∀ e, e < P → ∃ (K R : Type) (_ : Fintype K) (_ : Nonempty K)
    (_ : Fintype R) (_ : Nonempty R), Nonempty
      (CurrentPaths.Joint.Family.ProofData (I:=K) (U:=R) (f.path e) p d f.size P)

omit [Nonempty Ω] in
theorem FamilyData.path {P p d : ℕ} {f : Tests.Family P Ω} (hp : 0 < p) (ratio : 6*p ≤ d)
    (gen : FamilyData f p d) (e : ℕ) (he : e < P) :
    Window.PathBound (f.path e) p d f.size P := by
  obtain ⟨K,R,fk,nk,fr,nr,⟨data⟩⟩ := gen e he
  exact CurrentPaths.Joint.Family.lemma3 _ f.pos (by unfold Window.lengthAt; positivity)
    (by omega) ratio data

theorem execute {a b c p d threshold : ℕ} {param : Parameter}
    (solver : Solver param p d (a+b+c+26) threshold)
    (big : 512 ≤ t+1) (large : threshold ≤ t+1) (hp : 0 < p) (ratio : 6*p ≤ d)
    (deg₁ : Fintype.card Z = 2^13) (deg₂ : Fintype.card U = 2^13)
    (spec₁ : Spectral inner) (spec₂ : ∀ y, Spectral (outer y))
    (edges : Fintype.card E ≤ 2^(a*(t+1)))
    (dim : (Nat.log 2 (t+1)+1) * (Fintype.card J+1 + 2*(Fintype.card (Slot B.o)+1))
      ≤ b*(t+1)) (seeds : Fintype.card Ω ≤ 2^(c*(t+1)))
    (gen : FamilyData f p d) :
    let r := reduction G B (maps G B) inner outer f
    let m := (selected G B (maps G B) inner outer f).count
    let n := Fintype.card (Job G B (Start G B) Ω Z U)
    Scheduled G B (decide ((4*d*512^2)*solver.cost m n r.matrix ≤
      p*(t+1)^3*volume m n (t+1))) := by
  intro r m n
  have jobs := count_bound G B deg₁ deg₂ edges dim seeds
  have om : ∀ y, letI : Nonempty (Tests.Incoming G y) := populated G y
      Walk.Mixing (Walk.transition (outer y)) (1/32) := by
    intro y
    letI := populated G y
    exact mix13 _ deg₂ (spec₂ y)
  have restr : Restricted r.matrix m n :=
    fun i h => ⟨(r.restricted i h).1,fun j _ => (r.restricted i h).2 j⟩
  have param_ok : param.value r.matrix m n ∈ ({height r.matrix m n,
      Nat.log 2 (variation r.matrix m n+2), Nat.log 2 m} : Finset ℕ) := by
    cases param <;> simp [Parameter.value]
  have hm := (selected G B (maps G B) inner outer f).machine_bound jobs
  have suff := large.trans (r.common_scale hm _ param_ok).1
  exact Scheduled.mk (maps G B) inner outer f (maps_onto G B)
    (mix13 inner deg₁ spec₁) om big hp (by omega) (gen.path hp ratio)
    jobs param_ok (solver.feasible m n r.matrix r.hn r.n_le restr)
    (solver.approx m n r.matrix r.hn r.n_le restr suff)

end
end SharpFlow.Advice.Eliminate

