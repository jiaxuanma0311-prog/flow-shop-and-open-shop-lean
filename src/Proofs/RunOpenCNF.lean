import RunOpenSigned

/-! A direct input adapter from signed three-literal clauses. Each
    clause is replaced by (a,b,z) and (¬z,c,f), using a single reference
    f for the entire formula. The signed NAE constraints are invariant
    under complementation, so that f can always be made false. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}


def Satisfiable (i j k : Cl n → Literal m) : Prop :=
  ∃ x : Var m → Prop, ∀ c, meaning x (i c) ∨ meaning x (j c) ∨ meaning x (k c)

theorem local_nae (a b c : Prop) (h : a ∨ b ∨ c) :
    NAE a b (¬(a ∨ b)) ∧ NAE (¬¬(a ∨ b)) c False := by
  by_cases x : a <;> by_cases y : b <;> by_cases z : c <;> simp [NAE,x,y,z] at h ⊢

theorem local_sat (a b c z f : Prop) (hf : ¬f) (u : NAE a b z) (v : NAE (¬z) c f) :
    a ∨ b ∨ c := by
  by_cases x : a <;> by_cases y : b <;> by_cases w : z <;>
    by_cases t : c <;> simp [NAE,x,y,w,t,hf] at u v ⊢

theorem negate_nae (a b c : Prop) (h : NAE a b c) : NAE (¬a) (¬b) (¬c) := by
  by_cases x : a <;> by_cases y : b <;> by_cases z : c <;> simp [NAE,x,y,z] at h ⊢

theorem invert (x : Var m → Prop) (a : Literal m) :
    meaning (fun v => ¬x v) a = ¬ meaning x a := by
  cases h : a.2 <;> simp [meaning,h]

theorem normalized {i j k : Cl n → Literal m} (f : Var m) (sat : signed i j k) :
    ∃ x : Var m → Prop, ¬x f ∧
      ∀ c, NAE (meaning x (i c)) (meaning x (j c)) (meaning x (k c)) := by
  obtain ⟨x,h⟩ := sat
  by_cases q : x f
  · refine ⟨fun v => ¬x v,by simp [q],?_⟩
    intro c
    rw [invert,invert,invert]
    exact negate_nae _ _ _ (h c)
  · exact ⟨x,q,h⟩

def first (c : Cl n) : Cl (2*n+1) := ⟨c.val,by omega⟩
def second (c : Cl n) : Cl (2*n+1) := ⟨n+1+c.val,by omega⟩

def halves (A B : Cl n → Literal m) (c : Cl (2*n+1)) : Literal m :=
  if h : c.val < n+1 then A ⟨c.val,h⟩ else B ⟨c.val-(n+1),by omega⟩

theorem first_at (A B : Cl n → Literal m) (c : Cl n) : halves A B (first c) = A c := by
  simp [halves,first,c.isLt]

theorem second_at (A B : Cl n → Literal m) (c : Cl n) : halves A B (second c) = B c := by
  simp [halves,second,show ¬ n+1+c.val < n+1 by omega,Nat.add_sub_cancel_left]

theorem both (c : Cl (2*n+1)) :
    (∃ t : Cl n, c = first t) ∨ (∃ t : Cl n, c = second t) := by
  by_cases h : c.val < n+1
  · exact Or.inl ⟨⟨c.val,h⟩,rfl⟩
  · refine Or.inr ⟨⟨c.val-(n+1),by omega⟩,Fin.ext ?_⟩
    simp only [second]
    omega

def old (n : Nat) (v : Var m) : Var (m+n+2) := ⟨v.val,by omega⟩
def aux (m : Nat) (c : Cl n) : Var (m+n+2) := ⟨m+c.val,by omega⟩
def refVar (m n : Nat) : Var (m+n+2) := ⟨m+n+1,by omega⟩
def liftLit (n : Nat) (l : Literal m) : Literal (m+n+2) := (old n l.1,l.2)

variable (i j k : Cl n → Literal m)

def colA := halves (fun c => liftLit n (i c)) (fun c => (aux m c,true))
def colB := halves (fun c => liftLit n (j c)) (fun c => liftLit n (k c))
def colC (m n : Nat) := halves (fun c : Cl n => (aux m c,false)) (fun _ => (refVar m n,false))

def extendCNF (x : Var m → Prop) (w : Var (m+n+2)) :=
  if h : w.val < m then x ⟨w.val,h⟩
  else if g : w.val < m+n+1 then
    let c : Cl n := ⟨w.val-m,by omega⟩
    ¬ (meaning x (i c) ∨ meaning x (j c))
  else False

theorem extend_old (x : Var m → Prop) (l : Literal m) :
    meaning (extendCNF i j x) (liftLit n l) = meaning x l := by
  simp [meaning,liftLit,extendCNF,old,l.1.isLt]

theorem extend_aux (x : Var m → Prop) (c : Cl n) :
    extendCNF i j x (aux m c) = ¬ (meaning x (i c) ∨ meaning x (j c)) := by
  simp [extendCNF,aux,show ¬ m+c.val < m by omega,show m+c.val < m+n+1 by omega,
    Nat.add_sub_cancel_left]

theorem extend_ref (x : Var m → Prop) : extendCNF i j x (refVar m n) = False := by
  simp [extendCNF,refVar,show ¬m+n+1<m by omega]

theorem restrict_lit (x : Var (m+n+2) → Prop) (l : Literal m) :
    meaning x (liftLit n l) = meaning (fun v => x (old n v)) l := rfl

theorem encoded :
    signed (colA i) (colB j k) (colC m n) ↔ Satisfiable i j k := by
  constructor
  · intro sat
    obtain ⟨x,hf,h⟩ := normalized (refVar m n) sat
    refine ⟨fun v => x (old n v),?_⟩
    intro c
    have a := h (first c)
    have b := h (second c)
    simp only [colA,colB,colC,first_at,second_at] at a b
    exact local_sat _ _ _ (x (aux m c)) _ hf a b
  · rintro ⟨x,hx⟩
    refine ⟨extendCNF i j x,?_⟩
    intro d
    rcases both d with ⟨c,rfl⟩|⟨c,rfl⟩
    · simp only [colA,colB,colC,first_at,extend_old]
      change NAE _ _ (extendCNF i j x (aux m c))
      rw [extend_aux]
      exact (local_nae _ _ _ (hx c)).1
    · simp only [colA,colB,colC,second_at,extend_old]
      change NAE (¬extendCNF i j x (aux m c)) _ (extendCNF i j x (refVar m n))
      rw [extend_aux,extend_ref]
      exact (local_nae _ _ _ (hx c)).2

#print axioms encoded

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
