import RoutePolyGateData
namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}
namespace Gate
open FlowShop.Game.Projection.Bundle.Apply.Work
open Rows
open MatrixWork (Gates)
variable {I J : Type} {t : ℕ}

def oneAt (i z : W) := if z = i then W.nat 1 else W.nat 0
def diff (p a b z : W) := minus p (oneAt a z) (oneAt b z)
def neg (p a o b z : W) := minus p (oneAt a z) (diff p o b z)
def appendTerm (p pins u a z j : W) :=
  times p (pick u.snd j) (oneAt (orderedPair a (pick pins j)) z)
def aggregate (p pins u a z : W) :=
  W.nat (((mapW (ord pins) (appendTerm p pins u a z)).list.map W.num).sum % prime p)
def extra (p o pins u a z : W) :=
  plus p (plus p (times p u.fst (oneAt (orderedPair a o) z)) (aggregate p pins u a z)) (oneAt a z)

section
variable {p i j b z a o pins u : W → W}
theorem oneAt_poly (hi : m.poly i) (hz : m.poly z) : m.poly (fun s => oneAt (i s) (z s)) := by
  have h := m.branch (m.eq hz hi) (m.const (.nat 1)) (m.const (.nat 0))
  simp only [W.ok,decide_eq_true_eq] at h
  exact h

theorem diff_poly (hp : m.poly p) (ha : m.poly a) (hb : m.poly b) (hz : m.poly z) :
    m.poly (fun s => diff (p s) (a s) (b s) (z s)) :=
  minus_poly hp (oneAt_poly ha hz) (oneAt_poly hb hz)

theorem neg_poly (hp : m.poly p) (ha : m.poly a) (ho : m.poly o)
    (hb : m.poly b) (hz : m.poly z) :
    m.poly (fun s => neg (p s) (a s) (o s) (b s) (z s)) :=
  minus_poly hp (oneAt_poly ha hz) (diff_poly hp ho hb hz)

theorem term_poly (hp : m.poly p) (hc : m.poly pins) (hu : m.poly u) (ha : m.poly a)
    (hz : m.poly z) (hj : m.poly j) :
    m.poly (fun s => appendTerm (p s) (pins s) (u s) (a s) (z s) (j s)) :=
  times_poly hp (pick_poly (m.right hu) hj) (oneAt_poly (orderedPair_poly ha (pick_poly hc hj)) hz)

theorem aggregate_poly (hp : m.poly p) (hc : m.poly pins) (hu : m.poly u)
    (ha : m.poly a) (hz : m.poly z) :
    m.poly (fun s => aggregate (p s) (pins s) (u s) (a s) (z s)) := by
  have l := m.left m.identity
  have z := map_poly (v:=fun s => appendTerm (p s) (pins s) (u s) (a s) (z s)) (ord_poly hc)
    (term_poly (m.compose l hp) (m.compose l hc) (m.compose l hu) (m.compose l ha)
      (m.compose l hz) (m.right m.identity))
  exact m.mod (m.sum z) (prime_poly hp)

theorem extra_poly (hp : m.poly p) (ho : m.poly o) (hc : m.poly pins) (hu : m.poly u)
    (ha : m.poly a) (hz : m.poly z) :
    m.poly (fun s => extra (p s) (o s) (pins s) (u s) (a s) (z s)) :=
  plus_poly hp (plus_poly hp (times_poly hp (m.left hu)
    (oneAt_poly (orderedPair_poly ha ho) hz)) (aggregate_poly hp hc hu ha hz)) (oneAt_poly ha hz)
end

open FlowShop.Game
section
variable [LinearOrder I] {x : Index I} {o : I} [DecidableEq J] {y : Index J}
  {p : W} [Fact (t+1).Prime]

theorem one_eq (x : Index I) (o : I) (a z : Option (Slot o)) :
    oneAt (label x o a) (label x o z) =
      field (MatrixWork.basis (K:=ZMod (t+1)) a z) := by
  simp only [oneAt,(label_inj x o).eq_iff,MatrixWork.basis]
  split <;> simp [field]
  symm
  simpa only [Nat.cast_one] using
    (ZMod.val_natCast_of_lt (show 1 < t+1 from (Fact.out : (t+1).Prime).two_le))

theorem aggregate_eq (hp : p.list.length = t) (h : Ordered x)
    (y : Index J) (idx : J → I) (u : Seed (ZMod (t+1)) J) (a : I) (z : Option (Slot o)) :
    aggregate p (codeList (fun j => ident x (idx j)) y.items) (seed y u)
      (ident x a) (label x o z) =
    field ((y.items.map (fun j => u.2 j • MatrixWork.basis (K:=ZMod (t+1)) (MatrixWork.pair o a (idx j)))).sum z) := by
  let c := fun j => ident x (idx j)
  let term := fun j => u.2 j • MatrixWork.basis (K:=ZMod (t+1)) (MatrixWork.pair o a (idx j))
  let w := appendTerm p (codeList c y.items) (seed y u) (ident x a) (label x o z)
  have q (j : J) : w (ident y j) = field (term j z) := by
    simp only [w,appendTerm,seed,W.snd,Project.mark,value,c,← pair_label x o h,one_eq (t:=t),times_eq hp]
    rfl
  rw [aggregate,ord_eq y,mapW,ids,codeList_read,codeList_read,List.map_map,List.map_map]
  change W.nat ((y.items.map fun j => (w (ident y j)).num).sum % prime p) = _
  simp only [q,field,W.num,prime,hp]
  let ns := y.items.map (fun j => (term j z).val)
  have add : (ns.sum : ZMod (t+1)) = (y.items.map term).sum z := by
    unfold ns
    generalize y.items = l
    induction l with
    | nil => simp
    | cons v vs ih =>
      rw [List.map_cons,List.sum_cons,Nat.cast_add,ZMod.natCast_zmod_val,ih,
        List.map_cons,List.sum_cons,Pi.add_apply]
  have vz : (ns.sum : ZMod (t+1)).val = ns.sum % (t+1) := by rw [ZMod.val_natCast]
  exact congrArg W.nat (vz.symm.trans (congrArg ZMod.val add))

theorem extra_eq (hp : p.list.length = t) (h : Ordered x)
    (y : Index J) (idx : J → I) (u : Seed (ZMod (t+1)) J) (a : I) (z : Option (Slot o)) :
    extra p (ident x o) (codeList (fun j => ident x (idx j)) y.items) (seed y u)
      (ident x a) (label x o z) =
    field ((u.1 • MatrixWork.basis (K:=ZMod (t+1)) (MatrixWork.pair o a o) +
      (y.items.map (fun j => u.2 j • MatrixWork.basis (K:=ZMod (t+1)) (MatrixWork.pair o a (idx j)))).sum +
      MatrixWork.basis (K:=ZMod (t+1)) (A:=Slot o) (some (.inr a))) z) := by
  rw [extra,aggregate_eq hp h,← pair_label x o h,one_eq (t:=t)]
  have last := one_eq (t:=t) x o (some (.inr a)) z
  change oneAt (ident x a) (label x o z) = _ at last
  rw [last,seed,W.fst,times_eq hp,plus_eq hp,plus_eq hp]
  rfl
end
end Gate
end SharpFlow.RoutePoly
