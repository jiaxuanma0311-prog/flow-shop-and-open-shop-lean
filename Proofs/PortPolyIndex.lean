import PortPolyWalk

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers MatrixWork PathPoly
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
variable {D : Class} {m : Native D} {H : Provider} {α : Type} {t : ℕ}

def entries (a : Index α) (f : α → W) := seq (a.items.map f)

theorem lookup [DecidableEq α] (H : Provider) (a : Index α) (f : α → W)
    (inj : Function.Injective f) (x : α) (z : Fin t → MatrixWork.Port) (i : ℕ) (hi : i ≤ t) :
    look (entries a f) (f x) (turns z) i (tab H a.items.length (2^13)) =
      f (stepAt (walk H a.rank (2^13)) t x z i) := by
  have mapped (xs : List α) : (xs.map f).idxOf (f x) = xs.idxOf x := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      have e : (f y == f x) = (y == x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,inj.eq_iff]
      simp only [List.map_cons,List.idxOf_cons,e,ih]
  have keyEq : (entries a f).list.idxOf (f x) = (a.rank x).val := by
    rw [entries,list_seq,mapped]
    rfl
  rw [look,keyEq,trace_eq H a.rank x z i hi]
  simp only [W.num,rel,key,entries,list_seq,Index.rank,Equiv.coe_fn_mk,
    List.getElem?_map,List.getElem?_idxOf (a.covers _)]
  rfl

theorem look_graph (gen : Routine m H) (h : CheckOps m)
    {dict x z k : W → W} (hd : m.poly dict) (hx : m.poly x) (hz : m.poly z) (hk : m.poly k) :
    m.poly (fun s => look (dict s) (x s) (z s) (k s).num
      (tab H (dict s).list.length (2^13))) := by
  have p := tabulate gen hd (m.const (ids (2^12)))
    (n:=fun s => (dict s).list.length) (q:=fun _ => 2^12)
    (fun _ => rfl) (fun _ => by simp [ids]) (fun _ => (by decide : 3 ≤ (2:ℕ)^12))
  simp only [show (2:ℕ)^12+2^12=2^13 by norm_num] at p
  exact look_poly h hd hx hz hk p

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
