import CurrentCostOpenWire
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n m d : Nat} {x : W} {a b c : P}

def barP (a : P) := (a.test 0).branch ((P.lit 4).mul a.r)
  ((a.test 1).branch ((((P.lit 4).mul a.r.l).add (.lit 1)).add a.r.r.digit)
    ((((P.lit 4).mul (a.r.l.pack a.r.r)).add (.lit 3))))

theorem bar_at {u : Bar} (h : a.go n x = codeBar u) :
    (barP a).go n x = .nat (barId u) := by
  cases u with
  | arm t f =>
    cases f <;> simp [barP,P.go,P.test,P.digit,h,codeBar,W.fst,W.snd,W.num,W.ok,barId,digit]
  | _ =>
    simp [barP,P.go,P.test,P.pack,h,codeBar,W.fst,W.snd,W.num,W.ok,barId,pack]

def addressP (a : P) :=
  (a.test 0).branch ((P.lit 0).pack (a.r.l.pack (barP a.r.r)))
    ((a.test 1).branch ((P.lit 1).pack (a.r.l.pack ((barP a.r.r.l).pack a.r.r.r.digit)))
      ((a.test 2).branch ((P.lit 2).pack (a.r.l.pack (a.r.r.l.pack a.r.r.r)))
        ((P.lit 3).pack a.r)))

theorem address_at {s : Node m d} (h : a.go n x = codeNode s) :
    (addressP a).go n x = .nat (Construction.number s) := by
  cases s with
  | center v b =>
    have p : a.r.r.go n x = codeBar b := by simp only [P.go,h];rfl
    simp [addressP,P.go,P.test,P.pack,h,codeNode,W.fst,W.snd,W.num,W.ok,idx,
      bar_at p,Construction.number,pack]
  | leaf v b e =>
    have p : a.r.r.l.go n x = codeBar b := by simp only [P.go,h];rfl
    cases e <;> simp [addressP,P.go,P.test,P.pack,P.digit,h,codeNode,W.fst,W.snd,W.num,W.ok,idx,
      bar_at p,Construction.number,pack,digit]
  | _ =>
    simp [addressP,P.go,P.test,P.pack,h,codeNode,W.fst,W.snd,W.num,W.ok,idx,
      Construction.number,pack]

def lengthP (a : P) :=
  (a.test 0).branch (.lit 0) ((a.test 1).branch (.lit 3)
    ((a.test 3 |>.either (a.test 4)).branch (.lit 1) ((a.test 6).branch (.lit 4) (.lit 2))))

theorem length_at {e : Event (Var m) (Cl d)} (h : a.go n x = codeEvent e) :
    (lengthP a).go n x = .nat (duration e) := by
  cases e <;> simp [lengthP,P.go,P.test,h,codeEvent,W.fst,W.ok,duration]

def bankP (a : P) := (a.test 0).branch a.r.odd
  ((a.test 1).branch a.r.l.odd.neg a.r.r.odd)
theorem bank_at {u : Bar} (h : a.go n x = codeBar u) :
    (bankP a).go n x = .bit (bank u) := by
  cases u <;> simp [bankP,P.test,P.odd,P.go,h,codeBar,W.fst,W.snd,W.ok,W.num,bank,odd]

def sideP (a : P) := (a.test 0).branch (bankP a.r.r).neg
  ((a.test 1).branch (bankP a.r.r.l)
    ((a.test 2).branch a.r.r.r.odd.neg (.flag false)))

theorem side_at {s : Node m d} (h : a.go n x = codeNode s) :
    (sideP a).go n x = .bit (side s) := by
  cases s with
  | center v b =>
    have p : a.r.r.go n x = codeBar b := by simp only [P.go,h];rfl
    simp [sideP,P.go,P.test,h,codeNode,W.fst,W.ok,bank_at p,side]
  | leaf v b e =>
    have p : a.r.r.l.go n x = codeBar b := by simp only [P.go,h];rfl
    simp [sideP,P.go,P.test,h,codeNode,W.fst,W.ok,bank_at p,side]
  | _ =>
    simp [sideP,P.go,P.test,P.odd,h,codeNode,W.fst,W.snd,W.ok,W.num,side,odd]

def star (v b : P) := P.three (.tag 0 (v.pair b))
  (.tag 1 (v.pair (b.pair (.flag false)))) (.tag 1 (v.pair (b.pair (.flag true))))
def clause (z : P) := P.pair (.tag 3 z)
  ((P.rangeN 0 3).flat ((P.rangeN 0 3).map
    (.tag 2 ((P.arg.l.l.bind z).pair (P.arg.l.r.pair P.arg.r)))))
def copiesP (s : P) := (P.rangeN 0 3).map
  (((P.arg.l.bind (sideP s)).pair (P.arg.l.bind (addressP s))).pair P.arg.r)
def edge (s t e : P) := ((addressP s).pair (addressP t)).pair (lengthP e)
theorem edge_at {s t : Node m d} {e : Event (Var m) (Cl d)}
    (h : a.go n x = codeNode s) (g : b.go n x = codeNode t) (v : c.go n x = codeEvent e) :
    (edge a b c).go n x = recd ((Construction.number s,Construction.number t),duration e) := by
  simp only [edge,P.go,address_at h,address_at g,length_at v];rfl

theorem copies_at {s : Node m d} (h : a.go n x = codeNode s) :
    (copiesP a).go n x = codeList ax
      ((allFin 3).map (fun i => ((side s,Construction.number s),i))) := by
  simp only [copiesP,P.go,list_seq,List.map_map,Function.comp_def,W.snd,W.fst,side_at h,address_at h,Nat.zero_mul,Nat.zero_add]
  rfl

theorem clause_at {z : Cl d} (h : a.go n x = idx z) :
    (clause a).go n x = codeList codeNode (clauseNodes m z) := by
  simp only [clause,P.go,P.tag,h,W.snd,W.fst,Nat.zero_mul,Nat.zero_add,list_seq,
    List.map_map,Function.comp_def,List.flatMap_map]
  rfl

def barsP (a : P) :=
  (((a.rangeL 16 1).map (.tag 0 P.arg.r)).cat
    ((a.rangeL 4 0).flat (.two (.tag 1 (P.arg.r.pair (.flag false)))
      (.tag 1 (P.arg.r.pair (.flag true)))))).cat
    ((a.rangeL 1 0).flat ((P.rangeN 0 5).map (.tag 2 (P.arg.l.r.pair P.arg.r))))

theorem bars_at {q : Nat} (h : (a.go n x).list.length = q) :
    (barsP a).go n x = codeList codeBar (Sparse.bars q) := by
  have l : Sparse.links q = 16*q := by unfold Sparse.links Sparse.steps;omega
  simp only [barsP,P.go,h,P.tag,P.two,P.one,W.snd,W.fst,Nat.zero_mul,Nat.zero_add,
    Nat.one_mul,Nat.add_zero,list_seq,List.map_map,Function.comp_def,List.flatMap_map,
    Sparse.bars,codeList,List.map_append,List.map_flatMap,l,Sparse.steps]
  rfl

def placesP := (P.rangeN 6 7).flat
  ((P.rangeN 0 3).map (P.arg.l.r.pair P.arg.r))

theorem places_at :
    placesP.go n x = codeList spot (Sparse.places (N n)) := by
  have h : 6*n+7 = N n+1 := by unfold N width; omega
  simp only [placesP,P.go,h,list_seq,← enum,Nat.zero_mul,Nat.zero_add,
    List.map_map,Function.comp_def,List.flatMap_map,W.fst,W.snd,codeList,
    Sparse.places,List.map_flatMap]
  rfl

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
