import PortPolyWords
import RoutePolyGateData

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers MatrixWork
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.RoutePoly
open SharpFlow.RoutePoly.Rows (field)
open SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {α β : Type} {t : ℕ}

theorem list_rank [DecidableEq α] (a : Index α) (f : β → W) (z : Fin a.items.length → β) :
    tuple f z = entries a (fun x => f (z (a.rank x))) := by
  unfold tuple entries
  congr 1
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_map]
  have h : i < a.items.length := by simpa using hj
  have e := a.rank.apply_symm_apply (⟨i,h⟩ : Fin a.items.length)
  exact congrArg (fun j => f (z j)) e.symm

theorem vector_entries [DecidableEq α] (a : Index α) (b : Index β) (f : β → W) :
    entries (words b a.items.length) (tuple f) =
      entries (vectors a b) (fun y => entries a (fun x => f (y x))) := by
  unfold vectors
  rw [entries,entries,Index.via,List.map_map]
  apply congrArg seq
  apply List.map_congr_left
  intro z _
  exact list_rank a f z

theorem fields (t : ℕ) : ids (t+1) = entries (Index.field (t+1)) field := by
  rw [ids_eq,entries,entries,Index.field,Index.via,List.map_map]
  rfl

def seedList (p letters limit : W) : W := cross (ids (p.list.length+1))
  (strings (ids (p.list.length+1)) limit.list.length letters.list.length)

theorem seed_poly (ops : CheckOps m) {p a b : W → W}
    (hp : m.poly p) (ha : m.poly a) (hb : m.poly b) :
    m.poly (fun s => seedList (p s) (a s) (b s)) := by
  have alphabet : m.poly (fun s => ids ((p s).list.length+1)) := by
    simpa only [one_mul] using m.tabs hp 1 1
  exact cross_poly alphabet (strings_poly ops alphabet hb ha)

theorem seed_inj (a : Index α) : Function.Injective (@Gate.seed α t a) :=
  both_inj Rows.field_inj (Project.mark_inj a)

theorem seed_list [DecidableEq α] (a : Index α) (p letters limit : W)
    (hp : p.list.length = t) (ha : letters.list.length = a.items.length)
    (fit : (t+1)^a.items.length ≤ limit.list.length) :
    seedList p letters limit =
    entries (MatrixWork.seeds (t+1) a) (Gate.seed a) := by
  rw [seedList,hp,ha,fields t]
  have card : (Index.field (t+1)).items.length = t+1 := by rw [Index.size,ZMod.card]
  rw [string_table _ _ (by rw [card]; omega) (by rwa [card]),vector_entries a,cross_entries]
  rfl

theorem seed_row [DecidableEq α] (a : Index α) (x : FlowShop.Game.Seed (ZMod (t+1)) α) :
    Gate.seed a x = Rows.row (axis (optional a)) (packedRow x) := by
  simp only [Gate.seed,Project.mark,Rows.row,axis,MatrixWork.optional,packedRow,codeList,
    List.map_cons,List.map_map,Function.comp_def,seq]

theorem word_ports (b : ℕ) (fit : (2^13)^t ≤ b) :
    strings (ids (2^13)) b t =
    entries (words (Index.fin (2^13)) t) turns := by
  rw [ids_eq]
  have card : (Index.fin (2^13)).items.length = 2^13 := by rw [Index.size,Fintype.card_fin]
  exact string_table _ _ (by rw [card]; positivity) (by rwa [card])

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
