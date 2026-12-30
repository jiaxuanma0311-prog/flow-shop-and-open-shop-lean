import CurrentCostOpenWire
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

abbrev vert := codePair W.bit W.nat
theorem injVertex : Function.Injective vert := injPair (@W.bit.inj) (@W.nat.inj)

def keys (rs : P) := rs.map (.l (.r .arg))
def entry (rs e : P) := (rs.index (e.pos (keys rs)) (.pair .nil (.lit 0))).r

variable {n : Nat} {x : W} {a b : P} {rs : Records}

theorem keys_at (h : a.go n x = codeList recd rs) :
    (keys a).go n x = codeList ed (rs.map Prod.fst) := by
  simp only [keys,P.go,h,codeList_read,W.snd,codeList,list_seq,List.map_map]
  rfl

theorem entry_at (h : a.go n x = codeList recd rs) {e : Edge} (he : b.go n x = ed e) :
    (entry a b).go n x = W.nat (findWeight rs e).1 := by
  simp only [entry,P.go,h,keys_at h,he,codeList_read,map_rank injEd,W.num,
    findWeight,(scan_spec _ _).1]
  clear h
  induction rs with
  | nil => rfl
  | cons r t ih =>
    by_cases hr : e = r.1
    · simp [rank,hr,List.find?_cons,recd,codePair,W.snd]
    · have nr := Ne.symm hr
      simpa [rank,hr,nr,List.find?_cons] using ih

def selectEdges (a v : P) := (keys a).keep
  ((((P.arg.l.bind v).l.eq (.flag false)).both ((P.arg.l.bind v).r.eq P.arg.r.l)).either
    (((P.arg.l.bind v).l.eq (.flag true)).both ((P.arg.l.bind v).r.eq P.arg.r.r)))

theorem selected (h : a.go n x = codeList recd rs) {v : Vertex} (hv : b.go n x = vert v) :
    (selectEdges a b).go n x = codeList ed (hits rs v) := by
  simp only [selectEdges,P.go,keys_at h,codeList_read,W.fst,W.snd,hv]
  simp [hits,codeList,List.filter_map,ed,vert,codePair,W.ok,W.fst,W.snd,Function.comp_def]

def capacity (r v : P) :=
  let es := (selectEdges r v).dedup
  (es.len.eq (.lit 0)).branch (.lit 6) (es.map (entry (P.arg.l.bind r) P.arg.r)).sum

theorem capacity_at (h : a.go n x = codeList recd rs) {v : Vertex}
    (hv : b.go n x = vert v) :
    (capacity a b).go n x = .nat (load rs v).1 := by
  let es := distinctList (hits rs v)
  have ei (e : Edge) : (entry (P.arg.l.bind a) P.arg.r).go n (.pair x (ed e)) =
      W.nat (findWeight rs e).1 := entry_at (rs:=rs) (e:=e) (a:=P.arg.l.bind a)
        (b:=P.arg.r) (x:=.pair x (ed e)) (n:=n) h rfl
  have vals : (((P.dedup (selectEdges a b)).map (entry (P.arg.l.bind a) P.arg.r)).sum).go n x =
      W.nat (es.map (fun e => (findWeight rs e).1)).sum := by
    simp only [P.go,selected h hv,codeList_read,map_distinct injEd,list_seq,
      List.map_map,Function.comp_def,ei,W.num]
    rfl
  unfold capacity
  dsimp only
  rw [P.go,vals]
  simp only [P.go,selected h hv,codeList_read,map_distinct injEd,list_seq,List.length_map,
    W.nat.injEq,W.ok,decide_eq_true_eq,List.length_eq_zero_iff,load,(unique_spec _).1,
    walk_values,es]
  split <;> rfl

theorem split_cell (rs : Records) (x y : Index) :
    (cell rs x y).1 = if x.1 = y.1 then
      if (if x.1.1 then delta y.2 x.2 else delta x.2 y.2) < 6 - (load rs x.1).1 then 1 else 0
    else if x.1.1 ≠ y.1.1 ∧ x.2 = y.2 then
      (findWeight rs (if x.1.1 then (y.1.2,x.1.2) else (x.1.2,y.1.2))).1 else 0 := by
  rcases x with ⟨v,i⟩
  rcases y with ⟨w,j⟩
  by_cases h : v = w
  · subst w
    rcases v with ⟨b,k⟩
    have sh (i j : Fin 3) : shift i (delta i j) = j := by
      apply Fin.ext
      simp only [shift,delta]
      omega
    cases b <;> simp [cell,decodeCell,coord,sh]
  · rcases v with ⟨b,k⟩
    rcases w with ⟨c,l⟩
    cases b <;> cases c <;> simp only [cell,decodeCell,h,if_neg] <;>
      simp [coord] <;> first | rfl | (split <;> rfl)

def diff (i j : P) := (((j.add (.lit 3)).sub i).mod (.lit 3))
def lookupEntry (r x y : P) := (x.l.l).branch
    (entry r (y.l.r.pair x.l.r)) (entry r (x.l.r.pair y.l.r))
def cellP (r x y : P) := (x.l.eq y.l).branch
  (((x.l.l.branch (diff y.r x.r) (diff x.r y.r)).lt
    ((P.lit 6).sub (capacity r x.l))).branch (.lit 1) (.lit 0))
  ((((x.l.l.eq y.l.l).neg).both (x.r.eq y.r)).branch (lookupEntry r x y) (.lit 0))

theorem cell_at {c : P} {i j : Index} (h : a.go n x = codeList recd rs)
    (hi : b.go n x = ax i) (hj : c.go n x = ax j) :
    (cellP a b c).go n x = W.nat (cell rs i j).1 := by
  have vi : b.l.go n x = vert i.1 := by rw [P.go,hi];rfl
  have ej : (lookupEntry a b c).go n x = .nat
      (findWeight rs (if i.1.1 then (j.1.2,i.1.2) else (i.1.2,j.1.2))).1 := by
    unfold lookupEntry
    rw [P.go]
    have b1 : (b.l.l.go n x).ok = i.1.1 := by rw [P.go,vi];rfl
    rw [b1]
    split
    · apply entry_at h
      simp only [P.go,hi,hj]; rfl
    · apply entry_at h
      simp only [P.go,hi,hj]; rfl
  have cap := capacity_at h vi
  rw [split_cell]
  simp only [cellP,P.go,ej,cap,hi,hj,diff]
  rcases i with ⟨⟨u,s⟩,i⟩
  rcases j with ⟨⟨v,t⟩,j⟩
  cases u <;> cases v <;>
    simp [ax,codePair,idx,W.fst,W.snd,W.ok,W.num,delta,Fin.ext_iff] <;>
    repeat' first | rfl | split


end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
