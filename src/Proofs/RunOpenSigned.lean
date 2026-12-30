import RunOpenCensus

/-! Eliminate all negative literals using the repeated-variable clauses
    (x,x,y). In particular every new variable is guaranteed to appear. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

abbrev Literal (m : Nat) := Var m × Bool

def meaning (x : Var m → Prop) (l : Literal m) := if l.2 then ¬ x l.1 else x l.1

def signed (i j k : Cl n → Literal m) : Prop :=
  ∃ x : Var m → Prop, ∀ c, NAE (meaning x (i c)) (meaning x (j c)) (meaning x (k c))

def positive (v : Var m) : Var (2*m) := ⟨v.val,by omega⟩
def negative (v : Var m) : Var (2*m) := ⟨m+v.val,by omega⟩

def address (l : Literal m) : Var (2*m) := if l.2 then negative l.1 else positive l.1

def mainClause (m : Nat) (c : Cl n) : Cl (n+m) := ⟨c.val,by omega⟩
def extraClause (n : Nat) (v : Var m) : Cl (n+m) := ⟨n+1+v.val,by omega⟩

def entryMap (z : Cl n → Literal m) (opp : Bool) (c : Cl (n+m)) : Var (2*m) :=
  if h : c.val < n+1 then address (z ⟨c.val,h⟩)
  else
    let v : Var m := ⟨c.val-(n+1),by omega⟩
    if opp then negative v else positive v

theorem original (z : Cl n → Literal m) (opp : Bool) (c : Cl n) :
    entryMap z opp (mainClause m c) = address (z c) := by
  simp [entryMap,mainClause,c.isLt]

theorem extra (z : Cl n → Literal m) (opp : Bool) (v : Var m) :
    entryMap z opp (extraClause n v) = if opp then negative v else positive v := by
  simp [entryMap,extraClause,show ¬n+1+v.val<n+1 by omega,Nat.add_sub_cancel_left]

theorem clause_cases (c : Cl (n+m)) :
    (∃ t, c = mainClause m t) ∨ (∃ v, c = extraClause n v) := by
  by_cases h : c.val < n+1
  · exact Or.inl ⟨⟨c.val,h⟩,rfl⟩
  · refine Or.inr ⟨⟨c.val-(n+1),by omega⟩,Fin.ext ?_⟩
    simp only [extraClause]
    omega

def extendVal (x : Var m → Prop) (v : Var (2*m)) :=
  if h : v.val < m then x ⟨v.val,h⟩ else ¬x ⟨v.val-m,by omega⟩

theorem pos_val (x : Var m → Prop) (v : Var m) :
    extendVal x (positive v) = x v := by simp [extendVal,positive,v.isLt]

theorem neg_val (x : Var m → Prop) (v : Var m) :
    extendVal x (negative v) = ¬x v := by
  simp [extendVal,negative,show ¬ m+v.val < m by omega,Nat.add_sub_cancel_left]

theorem addr_val (x : Var m → Prop) (l : Literal m) :
    extendVal x (address l) = meaning x l := by
  cases b : l.2 <;> simp [meaning,address,b,pos_val,neg_val]

variable (i j k : Cl n → Literal m)

theorem no_unused :
    Reduced (entryMap i false) (entryMap j false) (entryMap k true) := by
  intro u
  by_cases h : u.val < m
  · let v : Var m := ⟨u.val,h⟩
    refine ⟨extraClause n v,0,?_⟩
    change entryMap i false (extraClause n v) = _
    rw [extra]
    rfl
  · let v : Var m := ⟨u.val-m,by omega⟩
    refine ⟨extraClause n v,2,?_⟩
    change entryMap k true (extraClause n v) = _
    rw [extra]
    apply Fin.ext
    change m+(u.val-m) = u.val
    omega

theorem remove_negations :
    Sat (entryMap i false) (entryMap j false) (entryMap k true) ↔ signed i j k := by
  classical
  constructor
  · rintro ⟨y,hy⟩
    let x := fun v => y (positive v)
    have agree (v : Var m) : y (negative v) = ¬x v := by
      have h := hy (extraClause n v)
      simp only [extra,Bool.false_eq_true,if_false,if_true] at h
      exact propext ((complement_clause _ _).mp h)
    have same (l : Literal m) : y (address l) = meaning x l := by
      cases b : l.2 <;> simp [address,meaning,b,agree,x]
    refine ⟨x,?_⟩
    intro c
    simpa only [original,same] using hy (mainClause m c)
  · rintro ⟨x,hx⟩
    refine ⟨extendVal x,?_⟩
    intro c
    rcases clause_cases c with ⟨t,rfl⟩|⟨v,rfl⟩
    · simpa only [original,addr_val] using hx t
    · simp [extra,pos_val,neg_val,complement_clause]

#print axioms remove_negations

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
