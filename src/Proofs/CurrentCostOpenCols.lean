import CurrentCostOpenWire
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n m d : Nat} {x : W} {a b c : P}

theorem map_array {A B} (f : A → B) (g : Fin m → A) :
    (List.ofFn g).map f = List.ofFn (fun i => f (g i)) := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp

theorem array_at {A} (f : A → W) (v : Fin m → A) {k e : Nat} (h : m = k*n+e)
    (body : P) (ok : ∀ i : Fin m, body.go n (.pair x (idx i)) = f (v i)) :
    ((P.rangeN k e).map body).go n x = codeArray f v := by
  simp only [P.go,list_seq,← h,← enum,List.map_map,Function.comp_def,ok,
    codeArray,allFin,map_array]

def widthP := (P.lit 3).mul (P.dim.add (.lit 1))
def namesP (a : P) := a.map P.arg.r.l
def numberP (a b : P) := (P.rangeN 1 1).map
  (let p := (P.arg.l.bind b).index P.arg.r .nil
   ((p.l.pos (P.arg.l.bind a)).mod widthP).pair p.r)

theorem names_at {u : Column n} (h : a.go n x = rawC u) :
    (namesP a).go n x = codeList W.nat (names u) := by
  simp only [namesP,P.go,h,rawC,codePair,codeArray,names,codeList,Function.comp_def,W.snd,W.fst,map_array,list_seq]

theorem number_at {u : Column n} {xs : List Nat} (h : a.go n x = codeList W.nat xs)
    (j : b.go n x = rawC u) :
    (numberP a b).go n x = cm (column xs u) := by
  unfold numberP cm
  apply array_at _ _ (by omega)
  intro i
  have read := read_array (codePair W.nat W.bit) u i .nil
  simp only [P.go,W.snd,W.fst,idx,W.num,widthP,h,codeList_read,j,rawC,read,
    codePair,map_rank (f:=W.nat) (@W.nat.inj),column,row_spec,numberRun,(rank_spec _ _).1,width]

def lowerBound := ((P.lit 2).mul P.dim).add (.lit 1)
def extraP := (widthP.add P.dim).add (.lit 2)

def liftRow (a c : P) := (a.index c .nil)
def leftP (a : P) := (P.arg.r.lt (P.dim.add (.lit 1))).branch
  (liftRow (P.arg.l.bind a) P.arg.r) ((widthP.add (P.arg.r.sub (P.dim.add (.lit 1)))).pair (.flag true))
def midP (a b : P) := (P.arg.r.lt (P.dim.add (.lit 1))).branch
  (liftRow (P.arg.l.bind a) P.arg.r)
  (liftRow (P.arg.l.bind b) (P.arg.r.sub (P.dim.add (.lit 1))))
def endP := (P.arg.r.lt (P.dim.add (.lit 1))).branch
  ((widthP.add P.arg.r).pair (.flag false))
  (((widthP.add P.dim).add (.lit 1)).pair (.flag false))

theorem left_at {u : Compact n} (h : a.go n x = cm u) (i : Cl (2*n+1)) :
    (leftP a).go n (.pair x (idx i)) = codePair idx W.bit (colA u i) := by
  unfold colA halves
  split
  · rename_i hi
    have r := read_array (codePair idx W.bit) u ⟨i.val,hi⟩ .nil
    simp only [leftP,P.go,liftRow,h,idx,W.num,W.ok,W.snd,W.fst,decide_eq_true_eq,hi,
      if_true,cm] 
    exact r
  · rename_i hi
    simp [leftP,P.go,widthP,idx,W.num,W.ok,W.snd,W.fst,hi,codePair,aux,width]

theorem mid_at {u v : Compact n} (h : a.go n x = cm u) (g : b.go n x = cm v)
    (i : Cl (2*n+1)) :
    (midP a b).go n (.pair x (idx i)) = codePair idx W.bit (colB u v i) := by
  unfold colB halves
  split
  · rename_i hi
    simp only [midP,P.go,liftRow,h,idx,W.num,W.ok,W.snd,W.fst,decide_eq_true_eq,hi,
      if_true,cm]
    exact read_array (codePair idx W.bit) u ⟨i.val,hi⟩ .nil
  · rename_i hi
    simp only [midP,P.go,liftRow,g,idx,W.num,W.ok,W.snd,W.fst,decide_eq_true_eq,hi,
      if_false,cm]
    exact read_array (codePair idx W.bit) v ⟨i.val-(n+1),by omega⟩ .nil

theorem end_at (i : Cl (2*n+1)) :
    endP.go n (.pair x (idx i)) = codePair idx W.bit (colC (width n) n i) := by
  unfold colC halves
  split <;> rename_i hi <;>
    simp [endP,P.go,widthP,idx,W.num,W.ok,W.snd,W.fst,hi,codePair,aux,width,refVar]

def finalCol (row : P) (opp : Bool) :=
  (P.rangeN 6 7).map ((P.arg.r.lt (lowerBound.add (.lit 1))).branch
    (row.r.branch (extraP.add row.l) row.l)
    (if opp then extraP.add (P.arg.r.sub (lowerBound.add (.lit 1))) else
      P.arg.r.sub (lowerBound.add (.lit 1))))

theorem col_at (z : Cl (2*n+1) → Literal (width n+n+2)) (opp : Bool)
    (ok : ∀ i, a.go n (.pair x (idx i)) = codePair idx W.bit (z i)) :
    (finalCol a opp).go n x = col (entryMap z opp) := by
  unfold finalCol col
  apply array_at _ _ (by unfold width;omega)
  intro i
  unfold entryMap
  by_cases hi : i.val < 2*n+1+1
  · rw [dif_pos hi]
    let j : Cl (2*n+1) := ⟨i.val,hi⟩
    have row : a.go n (.pair x (idx i)) = codePair idx W.bit (z j) := ok j
    have row' : a.go n (.pair x (.nat i.val)) = codePair idx W.bit (z j) := row
    change _ = idx (address (z j))
    cases hz : (z j).2 <;>
      simp only [P.go,lowerBound,extraP,widthP,idx,W.num,W.ok,W.snd,W.fst,
        row',codePair,hi,decide_eq_true_eq,if_true,address,hz,negative,positive,width]
    all_goals rfl
  · rw [dif_neg hi]
    cases opp <;> simp [P.go,lowerBound,extraP,widthP,W.num,W.ok,W.snd,idx,
      positive,negative,width,hi]

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
