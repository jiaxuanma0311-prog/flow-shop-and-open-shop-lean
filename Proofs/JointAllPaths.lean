import JointPorts
import JointMargin
import EliminateTraversal
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample
open Joint.Table Joint.Kernel Joint.Preorder Seed Seed.Existence Finset
open scoped Classical
noncomputable section

abbrev Rng (b P : ℕ) := Body (D b P) P (Rows P (b+793))
abbrev Ω (b P : ℕ) := Fin (2^P.log2) × Rng b P
def Graphs (b P : ℕ) :=
  ∀ i < levels (D b P) P, Graph (chain (D b P) (Rows P (b+793)) i).U

variable {P b : ℕ}
theorem seed_bits (b P : ℕ) :
    Fintype.card (Ω b P) = 2^(branchBits P (depthFactor (2^b)) (b+793)) := by
  rw [Fintype.card_prod,Fintype.card_fin,body_size,←pow_add]
  simp only [branchBits,D,levels,add_assoc]

structure Ready (hb : 2 ≤ b) (hp : 2 ≤ P) (R : Raw P (2^(D b P)) (Ω b P)) : Prop where
  height : ∀ e he, (R.gen e he).j < 2*(2^b)*P
  capUpper : ∀ e he, Forest.cap (R.gen e he).c (R.gen e he).j ≤ (4:ℝ)^(P-e)/4
  cfg : ∀ e he, (R.gen e he).c = dyadic b P hb hp
  depth : ∀ e he, (R.gen e he).d = D b P
  label : ∀ e he, (R.gen e he).label = Forest.index (D b P)
  idx : ∃ num : R.I ≃ Fin (2^P.log2), ∀ e he k, (R.gen e he).index k = (num k).val
  block : ∀ e he, (R.gen e he).block = marks P.log2
  ki : Fintype.card R.I ≤ 2^P.log2
  ui : Fintype.card R.U ≤ 2^(Raw.rest P (depthFactor (2^b)) (b+793))
  short : ∀ e he k, (draw R.U).E (fun u => (((R.gen e he).raw k u).length:ℝ))
    ≤ (Window.lengthAt P e:ℝ)*(3/10:ℝ)
  close : ∀ e he k, (draw R.U).E (fun u => (((R.gen e he).raw k u).length:ℝ))
    ≤ (Window.lengthAt P e:ℝ)/4*(1+1/(P:ℝ))
  align : ∀ e he A k, Nonempty ((R.gen e he).Alignment A k)

/-- Use a single good advice table and a common seed space at every level. -/
theorem with_table (hb : 2 ≤ b) (hp : 2 ≤ P) (large : 240*depthFactor (2^b) ≤ P)
    (graphs : Graphs b P) (table : Rows P (b+793) → ℕ → Toss b × PortString P)
    (rows : good table (width P.log2) (P^500) (1/(P:ℝ)^110)) :
    ∃ R : Raw P (2^(D b P)) (Ω b P), Ready hb hp R := by
  have port := fun i hi => port_string hp (graphs i hi)
  choose g ok using fun e (he : e < P) =>
    paper_generator hb hp large (by omega : 1 ≤ P-e) (Nat.sub_le _ _) (toss hb hp) table rows port
  let R : Raw P (2^(D b P)) (Ω b P) := {
    I := Fin (2^P.log2)
    U := Rng b P
    split := Equiv.refl _
    pos := by positivity
    room := fun e _ => space (Nat.sub_le P e) b
    gen := g
    inc := fun e he k u => ((ok e he).2.2.2.2.2.1 k u).1
    inside := fun e he k u i h => (((ok e he).2.2.2.2.2.1 k u).2 i h).2 }
  refine ⟨R,fun e he => (ok e he).2.2.2.2.2.2.2.2.2.1,
    fun e he => (ok e he).2.2.2.2.2.2.2.2.2.2,fun e he => (ok e he).1,fun e he => (ok e he).2.1,
    fun e he => (ok e he).2.2.1,⟨Equiv.refl _,fun e he k => congrFun (ok e he).2.2.2.1 k⟩,fun e he => (ok e he).2.2.2.2.1,?_,?_,
    fun e he => (ok e he).2.2.2.2.2.2.1,fun e he => (ok e he).2.2.2.2.2.2.2.1,
    fun e he => (ok e he).2.2.2.2.2.2.2.2.1⟩
  · exact (Fintype.card_fin _).le
  · exact (body_size _ _ _).le

theorem make (hb : 2 ≤ b) (hp : 2 ≤ P) (large : 240*depthFactor (2^b) ≤ P)
    (graphs : Graphs b P) :
    ∃ R : Raw P (2^(D b P)) (Ω b P), Ready hb hp R := by
  have hw : width P.log2 < 2*P := (boundaries (by unfold depthFactor at large; omega : 4 ≤ P)
    2 le_rfl).2.1
  obtain ⟨rows,h,_⟩ := paper_table hp (alphabet_size hp hb) hw
  exact with_table hb hp large graphs _ h
end
end SharpFlow.Advice.Eliminate.Traversal
