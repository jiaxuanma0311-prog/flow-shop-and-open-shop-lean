import EliminateJoint
import JointPad
import SeedExistParameters

namespace SharpFlow.Advice
namespace Eliminate
namespace Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample
open Joint.Table Joint.Kernel Real
open scoped Classical
noncomputable section

/-- The raw traversal and its seed decomposition precede padding.
Neither a path nor any reading bound is an input. -/
structure Raw (P J : ℕ) (Ω : Type) where
  I : Type
  U : Type
  [ki : Fintype I]
  [kn : Nonempty I]
  [ui : Fintype U]
  [un : Nonempty U]
  split : I × U ≃ Ω
  pos : 0 < J
  room : ∀ e, e < P → Window.lengthAt P e ≤ J
  gen : ∀ e, e < P → Generator J (Window.lengthAt P e) P I U
  inc : ∀ e he i u, List.Sorted (· < ·) ((gen e he).raw i u)
  inside : ∀ e he i u y, y ∈ (gen e he).raw i u → y < J

attribute [instance] Raw.ki Raw.kn Raw.ui Raw.un

namespace Raw

variable {P J : ℕ} {Ω : Type} (R : Raw P J Ω)

theorem adjust_one (e : ℕ) (he : e < P) :
    ∃ f : Ω → Fin (Window.lengthAt P e) → ℕ, (∀ w, StrictMono (f w)) ∧
      (∀ w i, f w i < J) ∧
      ∀ i u, ((R.gen e he).raw i u).length ≤ Window.lengthAt P e →
        ((R.gen e he).raw i u).Sublist (List.ofFn (f (R.split (i,u)))) := by
  let raw := fun w => (R.gen e he).raw (R.split.symm w).1 (R.split.symm w).2
  obtain ⟨f,s,b,h⟩ := adjust raw (R.room e he)
    (fun _ => R.inc _ _ _ _) (fun _ => R.inside _ _ _ _)
  refine ⟨f,s,b,fun i u => ?_⟩
  simpa [raw] using h (R.split (i,u))

def family : Tests.Family P Ω where
  size := J
  pos := R.pos
  path e := if he : e < P then (R.adjust_one e he).choose else fun _ _ => 0
  bounded := by
    intro e he
    rw [dif_pos he]
    exact (R.adjust_one e he).choose_spec.2.1
  inc := by
    intro e he
    rw [dif_pos he]
    exact (R.adjust_one e he).choose_spec.1

theorem inserted (e : ℕ) (he : e < P) (i : R.I) (u : R.U)
    (h : ((R.gen e he).raw i u).length ≤ Window.lengthAt P e) :
    ((R.gen e he).raw i u).Sublist (List.ofFn (R.family.path e (R.split (i,u)))) := by
  simpa only [family,dif_pos he] using (R.adjust_one e he).choose_spec.2.2 i u h

variable [Fintype Ω]
structure Estimates (p d : ℕ) where
  short : ∀ e he k, (draw R.U).E (fun u => (((R.gen e he).raw k u).length:ℝ))
      ≤ (Window.lengthAt P e:ℝ)*(3/10:ℝ)
  align : ∀ e he (A : Finset (ℕ × ℕ)), (∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P) →
      ∀ k : R.I, (R.gen e he).Alignment A k
  control : ∀ e he (A : Finset (ℕ × ℕ)),
      (∀ z ∈ A, z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P) →
      let g := R.gen e he
      (A.card:ℝ) / J < Forest.cap g.c g.j →
      (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split) →
      ∃ D : Scales (fun k : Good A (R.family.path e) R.split => g.sample A k.val)
        (refLaw A (Forest.cap g.c g.j)), (p:ℝ)*6 ≤ d*exp (-(20*(D.limit+log 2)))

omit [Fintype Ω] in
theorem data {p d : ℕ} (H : R.Estimates p d) : FamilyData R.family p d := by
  intro e he
  exact ⟨R.I,R.U,R.ki,R.kn,R.ui,R.un,
    ⟨⟨R.split,R.gen e he,R.inserted e he,H.short e he,fun A h k =>
        H.align e he A h k.val,H.control e he⟩⟩⟩

theorem reading {p d : ℕ} (hp : 0 < p) (h : 6*p ≤ d) (H : R.Estimates p d)
    (e : ℕ) (he : e < P) :
    Window.PathBound (R.family.path e) p d J P := (R.data H).path hp h e he

def rest (P C α : ℕ) :=
  2*(C*P) + (C*P/P.log2 + 1) * Seed.Existence.rowBits P α

theorem address {C α : ℕ} (ki : Fintype.card R.I ≤ 2^P.log2)
    (ui : Fintype.card R.U ≤ 2^(rest P C α)) :
    Nonempty (Ω ↪ (Fin (Seed.Existence.branchBits P C α) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [← Fintype.card_congr R.split,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Seed.Existence.branchBits,Nat.add_assoc,Nat.pow_add]
  exact Nat.mul_le_mul ki ui

end Raw
end
end Traversal

open FlowShop FlowShop.Game SharpFlow.Tests
set_option synthInstance.maxSize 1600

theorem Generated.of_raw {A : Algorithm} {cutoff L b h z C α u d k : ℕ}
    {F : Formula} {x v : Bits}
    {t : ℕ} [Fact (t+1).Prime] (g : Compact F x v k t b h z)
    (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
    {Ω Z U : Type} [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z]
    [Fintype U] [Nonempty U] [LinearOrder g.Tape] [DecidableEq g.Readout]
    [DecidableEq (Fin (4*z) → g.M.Y)]
    (inner : g.First p legal × Ω → Z → g.First p legal × Ω)
    (outer : ∀ y, g.Letter p legal y Ω Z → U → g.Letter p legal y Ω Z)
    {J : ℕ} (R : Traversal.Raw (t+1) J Ω)
    (ki : Fintype.card R.I ≤ 2^(t+1).log2)
    (ui : Fintype.card R.U ≤ 2^(Traversal.Raw.rest (t+1) C α))
    (iz : Fintype.card Z = 2^13) (ou : Fintype.card U = 2^13)
    (ispec : Spectral inner) (ospec : ∀ y, Spectral (outer y))
    (large : 512 ≤ t+1) (threshold : L ≤ t+1)
    (data : R.Estimates u d) :
    Generated A cutoff L b h z C α u d F x v k
      (let m := g.machines p legal inner outer R.family
       let n := g.jobs p legal Ω Z U
       let r := g.matrix p legal inner outer R.family
       decide ((4*d*512^2)*⌊A.time m n r⌋₊ ≤ u*(t+1)^3*volume m n (t+1))) := by
  obtain ⟨seed⟩ := R.address ki ui
  exact .computed g p legal inner outer R.family seed iz ou ispec ospec large threshold (R.data data)

end Eliminate
end SharpFlow.Advice

