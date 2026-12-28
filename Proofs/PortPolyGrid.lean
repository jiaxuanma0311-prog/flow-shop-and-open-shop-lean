import PortPolyIndex

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers MatrixWork
open FlowShop.Game.Projection.Bundle.Apply.Work

set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {α β : Type} {t : ℕ}

def both (f : α → W) (g : β → W) (x : α × β) := W.pair (f x.1) (g x.2)

theorem both_inj {f : α → W} {g : β → W} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (both f g) := by
  intro x y h
  have e := W.pair.inj h
  exact Prod.ext (hf e.1) (hg e.2)

def cross (a b : W) := seq (a.list.flatMap fun x => b.list.map fun y => W.pair x y)

theorem cross_poly {u v : W → W} (hu : m.poly u) (hv : m.poly v) :
    m.poly (fun s => cross (u s) (v s)) := by
  have r := m.right m.identity
  have l := m.left m.identity
  have out := m.flatten (m.map hu (m.map (m.compose l hv) (m.pair (m.right l) r)))
  simp only [list_seq,List.flatMap_map,Function.comp_def,W.fst,W.snd] at out
  exact out

private theorem cross_eq (xs : List α) (ys : List β) (f : α → W) (g : β → W) :
    ((xs.map f).flatMap fun x => (ys.map g).map fun y => W.pair x y) =
      (xs ×ˢ ys).map (both f g) := by
  have e : xs ×ˢ ys = xs.flatMap (fun a => ys.map (Prod.mk a)) := rfl
  simp only [e,List.map_flatMap,List.flatMap_map,Function.comp_def,List.map_map,both]

theorem cross_entries (a : Index α) (b : Index β) (f : α → W) (g : β → W) :
    cross (entries a f) (entries b g) = entries (a.prod b) (both f g) := by
  simp only [cross,entries,list_seq,Index.prod,cross_eq]

def val {n : ℕ} (x : Fin n) := W.nat x.val

theorem val_inj {n : ℕ} : Function.Injective (@val n) :=
  fun _ _ e => Fin.ext (W.nat.inj e)

theorem ids_eq (n : ℕ) : ids n = entries (Index.fin n) val := by
  unfold ids entries Index.fin
  congr 1
  exact List.ext_getElem (by simp) (fun i _ _ => by simp [val])

theorem turns_inj : Function.Injective (@turns t) := by
  intro a b h
  have e := congrArg W.list h
  simp only [turns,list_seq] at e
  funext i
  have v := congrArg (fun l : List W => l[i.val]?) e
  simp only [List.getElem?_ofFn,dif_pos i.isLt,Option.some.injEq,W.nat.injEq] at v
  exact Fin.ext v

def same (edges y : W) := seq (edges.list.filter fun e => decide (e.snd.fst = y))

theorem same_poly {u v : W → W} (hu : m.poly u) (hv : m.poly v) :
    m.poly (fun s => same (u s) (v s)) :=
  m.keep hu (m.eq (m.left (m.right (m.right m.identity))) (m.compose (m.left m.identity) hv))

theorem fibre_eq [DecidableEq β] (a : Index α) (r : α → β)
    (f : α → W) (g : β → W) (hg : Function.Injective g)
    (right : ∀ e, (f e).snd.fst = g (r e)) (y : β) :
    same (entries a f) (g y) = entries (a.fibre r y) (fun e => f e.val) := by
  have h : ∀ x ∈ a.items.filter (fun x => decide (r x = y)), r x = y :=
    fun _ p => of_decide_eq_true (List.mem_filter.mp p).2
  simp only [same,entries,list_seq,Index.fibre,Index.select,List.filter_map,
    Function.comp_def,right,hg.eq_iff]
  exact congrArg seq (List.attachWith_map_val (f:=f) h).symm

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
