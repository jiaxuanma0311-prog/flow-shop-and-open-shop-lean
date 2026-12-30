import GamePolyIncidence
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots
namespace Incidence
variable {M : Bundle} {u a A C k : ℕ} (s : Source M (u^8) a)
    {D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M)}
    (v : Physical D) (Z : D.D.Z ↪ W) (ht : 16 ≤ u^8) (ha : 225 ≤ a)

noncomputable def answers (D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M))
    (ht : 16 ≤ u^8) (ha : 225 ≤ a) :=
  letI := s.eqX
  (Book.input s).pack D ht ha

def labelZ (z : M.X × D.D.Z) : W :=
  letI := s.eqX
  .pair (addr s.state.order.X z.1) (Z z.2)

theorem labelZ_inj : Function.Injective (labelZ s Z) := by
  letI := s.eqX
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simp [labelZ,addr_eq,Z.injective.eq_iff]

theorem target_ok (y : Item s D) :
    target (data s v Z ht ha) (addrRow s D y) =
      labelZ s Z (((answers s D ht ha).decoder.compose.right y).val) := by
  letI := D.eqR
  letI := D.eqJ
  letI := s.eqX
  rcases y with ⟨j,e,i,ρ⟩
  change W.pair (oldLeft (data s v Z ht ha) (edgeId s e))
      (Slots.get (row (data s v Z ht ha) (edgeId s e)
        (.pair (Slots.wire s i) (addr D.seed ρ))).fst (addr D.query j)) = _
  rw [oldLeft_ok,row_ok]
  dsimp only [Decode.rawRow,W.fst]
  rw [Slots.get_tab]
  rfl

theorem same_target (x y : Item s D) :
    target (data s v Z ht ha) (addrRow s D x) = target (data s v Z ht ha) (addrRow s D y) ↔
    (answers s D ht ha).decoder.compose.right x = (answers s D ht ha).decoder.compose.right y := by
  rw [target_ok,target_ok,(labelZ_inj s Z).eq_iff,Subtype.ext_iff]

variable (H : SharpFlow.Tests.Ports.Numbered.Provider) {L : Class} {m : Native L}
def jump (input y k : W) :=
  Move.travel H input.fst.list.length (group input.snd y) y k

theorem jump_poly (h : CheckOps m) (r : PortPoly.Routine m H)
    {a b c : W → W} (size : m.poly a) (y : m.poly b) (k : m.poly c) :
    m.poly (fun z => jump H (a z) (b z) (c z)) :=
  Move.travel_poly h r (m.left size) (group_poly (m.right size) y) y k

theorem jump_ok (hu : 16 ≤ u) (y : Item s D) (k : Fin (SharpFlow.Tests.Ports.Numbered.degreeOf u)) :
    letI := D.eqR
    letI := D.eqJ
    letI := D.eqZ
    letI := s.eqE
    letI := s.eqX
    letI := s.eqI
    let z := (answers s D ht ha).decoder.compose.right
    jump H (.pair (ids u) (data s v Z ht ha)) (addrRow s D y) (.nat k.val) =
      addrRow s D (Work.Ports.moveAt H (axis s D) z u (z y) ⟨y,rfl⟩ k).val := by
  letI := D.eqR
  letI := D.eqJ
  letI := D.eqZ
  letI := s.eqE
  letI := s.eqX
  letI := s.eqI
  change Move.travel H (ids u).list.length (group (data s v Z ht ha) _) _ _ = _
  rw [ids_length,group,all_ok]
  exact Move.linked H hu (axis s D) (answers s D ht ha).decoder.compose.right
    (addr_inj s (D:=D)) _ (same_target s v Z ht ha) y k
end Incidence

end SharpFlow.Advice.Eliminate.GamePoly
