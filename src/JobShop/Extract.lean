import JobShop.Route
namespace JS.Route
open Finset Overlap
noncomputable section
open scoped Classical
variable {J T : Type} [Fintype J] [DecidableEq J] [DecidableEq T]
variable {q D A g R m C : ℕ}
variable {X : System J T D A g q m} {S : Starts ℕ J D A g q R m}

def st (X : System J T D A g q m) (S : Starts ℕ J D A g q R m) (j : J) (u : Block D A g q R) :=
  S j u true (mach X j u)
def slots (X : System J T D A g q m) (S : Starts ℕ J D A g q R m) (j : J) (u : Block D A g q R) :=
  Ico (st X S j u) (st X S j u + len R q u.2.1)
def times (X : System J T D A g q m) (S : Starts ℕ J D A g q R m) (j : J) :=
  univ.biUnion (slots X S j)
def active (X : System J T D A g q m) (S : Starts ℕ J D A g q R m) :=
  univ.biUnion fun j => (times X S j).image fun t => (t,j)

@[simp] theorem mem_active (j : J) (t : ℕ) :
    (t,j) ∈ active X S ↔ t ∈ times X S j := by simp [active]

theorem step (h : Schedule X S C) {j u v} (o : before X j u v) :
    st X S j u + len R q u.2.1 ≤ st X S j v := by
  simpa [st,dur] using h.chain j u v true true (mach X j u) (mach X j v) (.inl o)

theorem ordered (h : Schedule X S C) {j u v t l} (at1 : t ∈ slots X S j u)
    (at2 : l ∈ slots X S j v) (time : t ≤ l) : before X j u v ∨ u = v := by
  rcases total X j u v with o|o|o
  · exact .inl o
  · exact .inr o
  · have a := (mem_Ico.mp at1).1
    have b := (mem_Ico.mp at2).2
    have z := step h o
    omega

theorem active_volume (h : Schedule X S C) :
    (active X S).card = Fintype.card J * (D*A*g*(q*R^(q+1))) := by
  have one (j : J) : (times X S j).card = D*A*g*(q*R^(q+1)) := by
    unfold times
    rw [card_biUnion,←volume]
    · exact sum_congr rfl fun u _ => by simp [slots]
    intro u _ v _ ne
    refine disjoint_left.mpr fun t ht ht' => ?_
    rcases total X j u v with o|o|o
    · have a := (mem_Ico.mp ht).2
      have b := (mem_Ico.mp ht').1
      have z := step h o
      omega
    · contradiction
    · have a := (mem_Ico.mp ht').2
      have b := (mem_Ico.mp ht).1
      have z := step h o
      omega
  unfold active
  rw [card_biUnion]
  · have cast (j : J) : ((times X S j).image fun t => (t,j)).card = D*A*g*(q*R^(q+1)) := by
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),one]
    simp [cast]
  intro i _ j _ ne
  refine disjoint_left.mpr ?_
  rintro ⟨t,k⟩ ht ht'
  simp at ht ht'
  exact ne (ht.2.trans ht'.2.symm)

variable [Nonempty (Block D A g q R)]
def pick (X : System J T D A g q m) (S : Starts ℕ J D A g q R m) (j : J) (t : ℕ) :=
  if h : ∃ u, t ∈ slots X S j u then h.choose else Classical.arbitrary (Block D A g q R)

theorem picks {j t} (ht : (t,j) ∈ active X S) : t ∈ slots X S j (pick X S j t) := by
  have a : ∃ u, t ∈ slots X S j u := by simpa [active,times] using ht
  rw [pick,dif_pos a]
  exact a.choose_spec

def history (X : System J T D A g q m) (S : Starts ℕ J D A g q R m) (j : J) (t : ℕ) :=
  ((times X S j).filter fun l => l ≤ t).sup (fun l => rank (pick X S j l).1)

theorem history_mono (j : J) : Monotone (history X S j) := by
  intro t l e
  unfold history
  apply Finset.sup_le
  intro u hu
  exact le_sup (f:=fun u => rank (pick X S j u).1) (mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.trans e⟩)

theorem history_at (h : Schedule X S C) {j t} (ht : (t,j) ∈ active X S) :
    history X S j t = rank (pick X S j t).1 := by
  apply le_antisymm
  · unfold history
    apply Finset.sup_le
    intro u hu
    obtain ⟨a,l⟩ := mem_filter.mp hu
    rcases ordered h (picks (mem_active _ _ |>.mpr a)) (picks ht) l with o|o
    · apply (idx_le _).1
      rcases o with o|o
      · exact o.le
      · rw [o.1]
    · rw [o]
  · exact le_sup (f:=fun u => rank (pick X S j u).1) (mem_filter.mpr ⟨(mem_active _ _).mp ht,le_rfl⟩)

def trace (X : System J T D A g q m) (S : Starts ℕ J D A g q R m) : Trace J T q where
  w := active X S
  cand j t := history X S j t / A
  pass j t := history X S j t % A
  recId j t := idx (pick X S j t).1
  tag j t := X.tag j (pick X S j t).1
  code := X.code
  letter j t := (pick X S j t).2.1
  rep j t := (pick X S j t).2.2.val
  start j t := st X S j (pick X S j t)

theorem cand_pass (h : Schedule X S C) (ha : 0 < A) {j t} (ht : (trace X S).hit j t) :
    (trace X S).cand j t = (pick X S j t).1.1.val ∧
    (trace X S).pass j t = (pick X S j t).1.2.1.val := by
  simp [trace,history_at h ht,rank,Nat.mul_add_div ha,
    Nat.mod_eq_of_lt (pick X S j t).1.2.1.isLt, Nat.div_eq_of_lt (pick X S j t).1.2.1.isLt,
    Nat.add_mul_div_right _ _ ha,add_comm]

theorem projected (h : Schedule X S C) (hd : 0 < D) (ha : 0 < A) :
    (trace X S).Ordered D A g R C := by
  refine ⟨?_,?_,?_,?_,?_,fun _ _ _ => idx_lt _,?_,?_,?_,fun _ _ _ => Fin.isLt _,?_,?_,?_⟩
  · rintro ⟨t,j⟩ ht
    have a := (mem_Ico.mp (picks (X:=X) (S:=S) (j:=j) (t:=t) ht)).2
    apply a.trans_le
    simpa [st,dur] using h.done j (pick X S j t) true (mach X j (pick X S j t))
  · intro j t
    apply (Nat.div_lt_iff_lt_mul ha).mpr
    apply (Finset.sup_lt_iff (by positivity : 0 < D*A)).mpr
    intro l _
    let r := (pick X S j l).1
    have a := Nat.mul_le_mul_right A r.1.isLt
    rw [Nat.succ_mul] at a
    exact (Nat.add_lt_add_left r.2.1.isLt _).trans_le a
  · exact fun j _ _ l => Nat.div_le_div_right (history_mono j l)
  · exact fun _ _ => Nat.mod_lt _ ha
  · intro j
    simpa only [trace,mul_comm _ A,Nat.div_add_mod] using (history_mono (X:=X) (S:=S) j)
  · intro j t u ht hu l
    change idx (pick X S j t).1 ≤ idx (pick X S j u).1
    rcases ordered h (picks ht) (picks hu) l with (o|o)|o
    · exact o.le
    · rw [o.1]
    · rw [o]
  · intro j t u _ _ e
    exact congrArg (X.tag j) (idx_inj e)
  · intro j t u ht hu e l
    have z : (pick X S j t).1 = (pick X S j u).1 := idx_inj e
    dsimp only [trace]
    rcases ordered h (picks ht) (picks hu) l with (o|⟨_,o|o⟩)|o
    · rw [z] at o;exact (lt_irrefl _ o).elim
    · unfold pos at o;rw [←z] at o;exact o.le
    · rw [o.1]
    · rw [o]
  · intro j t ht
    exact mem_Ico.mp (picks ht)
  · intro j t u _ _ e f
    have z : (pick X S j t).1 = (pick X S j u).1 := idx_inj e
    have eq : Function.Injective (fun a : Letter q R => (a.1,a.2.val)) := by
      rintro ⟨c,i⟩ ⟨d,k⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,l⟩ := he
      rw [Fin.ext l]
    exact congrArg (st X S j) (Prod.ext z (eq f))
  · intro i j t l ne hi ht hl tl _ no
    let v := pick X S j l
    let u := pick X S j t
    let w := pick X S i t
    let b := mach X i w
    have o : before X j u v := (ordered h (picks ht) (picks hl) tl).resolve_right (by
      intro eq
      apply no
      exact congrArg (fun a : Block D A g q R => (a.2.1,a.2.2.val)) eq)
    refine ⟨S j v false b,?_,?_,?_⟩
    · simpa [Trace.ends,trace,st,dur,u,v] using h.chain j u v true false (mach X j u) b (.inl o)
    · simpa [trace,st,dur,v] using h.chain j v v false true b (mach X j v)
        (.inr ⟨rfl,.inl (by decide)⟩)
    · simpa [Trace.ends,trace,st,dur,b,v,w] using h.disjoint j i v w false true b ne.symm
end
end JS.Route
