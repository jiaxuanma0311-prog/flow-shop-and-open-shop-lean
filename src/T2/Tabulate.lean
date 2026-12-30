import T2.Clock
import UniformWorkHeader
namespace FinalT2.Export
open SharpFlow SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.PortPoly CheckWork
open FinalT2.Path
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option exponentiation.threshold 1000
variable {D : Class} {M : Native D} {H : Provider} {P N L : ℕ}

def runAll (f : W → W) (w : W) : W :=
  seq ((ids (prime w)).list.map (fun e =>
    seq ((ids (enumerated (prime w))).list.map (fun z => f (.pair (.pair w e) z)))))

theorem two_maps {f g h : W → W} (hf : M.poly f) (hg : M.poly g) (hh : M.poly h) :
    M.poly (fun w => seq ((f w).list.map (fun e =>
       seq ((g w).list.map (fun z => h (.pair (.pair w e) z)))))) := by
  have a := M.map hf (M.map (M.compose (M.left M.identity) hg) hh)
  simp only [W.fst] at a
  exact a

theorem runAll_cost (ops : CheckOps M) {f : W → W} (hf : M.poly f) :
    M.poly (runAll f) :=
  two_maps (clock ops) (enum_cost ops) hf

theorem on_ids {A : Type} (T : Fin N → A) (v : A → W) (F : W → W)
    (h : ∀ i : Fin N, F (.nat i.val) = v (T i)) :
    (ids N).list.map F = (List.ofFn T).map v := by
  rw [ids,list_seq,List.map_map]
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  have hi' : i < N := by simpa using hi
  simpa [hi'] using h ⟨i,hi'⟩

theorem runAll_ok (u : Tests.Family P (Fin N)) (w : W) (f : W → W)
    (q : prime w = P) (r : enumerated P = N)
    (h : ∀ (e : Fin P) (z : Fin N), f (.pair (.pair w (.nat e.val)) (.nat z.val)) =
      seq ((List.ofFn (u.path e.val z)).map W.nat)) :
    runAll f w = encPaths (toArray u) := by
  rw [runAll,q,r,encPaths,toArray,List.toList_toArray]
  congr 1
  apply on_ids
  intro i
  rw [List.toList_toArray]
  congr 1
  apply on_ids
  intro j
  rw [List.toList_toArray]
  exact h i j

theorem paths_eq (H : Provider) (P : ℕ) (hp : 2 ≤ P) (e : ℕ) (z : Fin (2^seedBits P)) :
    List.ofFn ((family H P hp).path e z) =
      generated P hp (port H) (4^(P-e)) z := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_ofFn,generated,pad_length (positions P (Nat.sub_le P e))]
    rfl
  · intro j h k
    rw [List.getElem_ofFn]
    rfl

def OnePath (M : Native D) (H : Provider) (L : ℕ) : Prop :=
  ∃ f, M.poly f ∧ ∀ x : List Bool, let P := Prime.row x.length + 2
    L ≤ P → ∀ (e : Fin P) (z : Fin (2^seedBits P)),
    f (.pair (.pair (bits x) (.nat e.val)) (.nat z.val)) =
      seq ((generated P (by omega) (port H) (4^(P-e.val)) z).map W.nat)

#print axioms runAll_cost
#print axioms runAll_ok
#print axioms paths_eq
end FinalT2.Export
