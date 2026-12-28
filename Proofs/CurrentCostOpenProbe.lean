import CurrentCostOpenNodes
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n : Nat} {x : W} {a b c : P}

def readZ (d u p : P) := (p.eq (.lit 0)).branch (d.l.index u .nil)
  ((p.eq (.lit 1)).branch (d.r.l.index u .nil) (d.r.r.index u .nil))

variable {i j k : Col n}
theorem read_at {z : Z n} {p : Port} (h : a.go n x = dat (i,j,k))
    (g : b.go n x = idx z) (w : c.go n x = idx p) :
    (readZ a b c).go n x = idx (value i j k z p) := by
  simp only [readZ,P.go,h,g,w,dat,codePair,W.fst,W.snd,W.ok,decide_eq_true_eq,
    col,idx,W.num,read_array idx i z,read_array idx j z,read_array idx k z,
    W.nat.injEq]
  simp only [value,pick,Fin.ext_iff,Fin.val_zero,Fin.val_one]
  split <;> first | rfl | split <;> rfl

def usedP (d v : P) := placesP.keep
  ((readZ (P.arg.l.bind d) P.arg.r.l P.arg.r.r).eq (P.arg.l.bind v))

theorem used_at {v : V n} (h : a.go n x = dat (i,j,k)) (g : b.go n x = idx v) :
    (usedP a b).go n x = codeList spot (uses i j k v) := by
  have rd (p : Loc n) :
      (readZ (P.arg.l.bind a) P.arg.r.l P.arg.r.r).go n (.pair x (spot p)) =
        idx (whereAt i j k p) :=
    read_at (a:=P.arg.l.bind a) (b:=P.arg.r.l) (c:=P.arg.r.r)
      (i:=i) (j:=j) (k:=k) (x:=.pair x (spot p)) (z:=p.1) (p:=p.2) h rfl rfl
  simp only [usedP,P.go,places_at,codeList_read,List.filter_map,Function.comp_def,rd,
    W.ok,W.fst,g,injIdx.eq_iff,codeList,list_seq,uses]

def countP (d s : P) := ((s.test 0).either (s.test 1)).branch
  (usedP d s.r.l).len (.lit 0)
def slotP (d s : P) := (s.test 2).branch
  ((s.r.l.pair s.r.r.l).pos (usedP d (readZ d s.r.l s.r.r.l))) (.lit 0)
def placeP (d s e : P) := (((s.test 1).both (s.r.r.l.test 2)).both (e.test 5)).branch
  ((usedP d e.r).index s.r.r.l.r.l ((P.lit 0).pair (.lit 0)))
  ((P.lit 0).pair (.lit 0))

theorem count_at {s : Site n} (h : a.go n x = dat (i,j,k)) (g : b.go n x = codeNode s) :
    (countP a b).go n x = .nat (qRun i j k s).1 := by
  cases s with
  | center v bar | leaf v bar _ =>
    have iv : b.r.l.go n x = idx v := by simp only [P.go,g];rfl
    simp [countP,P.go,P.test,g,codeNode,W.fst,W.ok,used_at h iv,
      qRun,(count_spec _ _ _ _).1,count]
  | _ => simp [countP,P.go,P.test,g,codeNode,W.fst,W.ok,qRun]

theorem slot_at {s : Site n} (h : a.go n x = dat (i,j,k)) (g : b.go n x = codeNode s) :
    (slotP a b).go n x = .nat (sRun i j k s).1 := by
  cases s with
  | path z p d =>
    have iz : b.r.l.go n x = idx z := by simp only [P.go,g];rfl
    have ip : b.r.r.l.go n x = idx p := by simp only [P.go,g];rfl
    have rd := used_at h (read_at h iz ip)
    have inj : Function.Injective (@spot (N n)) := injPair injIdx injIdx
    simp only [slotP,P.go,P.test,g,codeNode,W.fst,W.snd,W.ok,rd,
      codeList_read,sRun,(slot_spec _ _ _ _ _).1,slot]
    exact congrArg W.nat (map_rank inj (z,p) _)
  | _ => simp [slotP,P.go,P.test,g,codeNode,W.fst,W.ok,sRun]

theorem get_spot (zs : List (Loc n)) (o : Nat) :
    ((zs.map spot)[o]?).getD (.pair (.nat 0) (.nat 0)) =
      spot ((zs[o]?).getD (⟨0,by omega⟩,0)) := by
  rw [List.getElem?_map]
  cases zs[o]? <;> rfl

theorem place_at {s : Site n} {e : Ev n} (h : a.go n x = dat (i,j,k))
    (g : b.go n x = codeNode s) (w : c.go n x = codeEvent e) :
    (placeP a b c).go n x = spot (zRun i j k s e).1 := by
  cases s with
  | leaf u bar f =>
    cases bar with
    | occ o r =>
      cases e with
      | path1 v =>
        have iv : c.r.go n x = idx v := by simp only [P.go,w];rfl
        simp only [placeP,P.go,P.test,used_at h iv,g,codeNode,codeBar,w,codeEvent,
          W.snd,W.fst,W.ok,W.num,codeList_read,zRun,(place_spec _ _ _ _ _).1,get]
        exact get_spot _ _
      | _ => simp [placeP,P.test,P.go,g,w,codeNode,codeBar,codeEvent,W.snd,W.fst,W.ok,
          zRun,spot,idx,codePair]
    | _ => simp [placeP,P.test,P.go,g,codeNode,codeBar,W.snd,W.fst,W.ok,
          zRun,spot,idx,codePair]
  | _ => simp [placeP,P.test,P.go,g,codeNode,W.fst,W.ok,zRun,spot,idx,codePair]

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
