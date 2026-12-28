import OpenShop

/-!
Short schedules on a processing-time matrix.  All descriptions of
subgraphs below are structural: none refers to a start time.
-/

namespace FlowShop.OpenShop.Global

abbrev Edge := Nat × Nat
abbrev Matrix := Edge → Nat

def Meet (e f : Edge) : Prop := e ≠ f ∧ (e.1 = f.1 ∨ e.2 = f.2)

/- A finite matrix may be extended by zeros. Empty operations may all
be placed at time zero. We use only operations of positive length. -/
structure Seven (P : Matrix) (s : Edge → Nat) : Prop where
  finish : ∀ e, 0 < P e → s e + P e ≤ 7
  disjoint : ∀ e f, Meet e f → 0 < P e → 0 < P f → Apart (s e) (P e) (s f) (P f)

/- B e k means that e starts at or after integer time k. Rather than
assuming the existence of rounded starts, retain only the lower bounds
transported across each ordered pair of conflicting operations. -/
def Before (P : Matrix) (B : Edge → Nat → Prop) (e f : Edge) : Prop :=
  ∀ k, B e k → B f (k + P e)

structure ShortCuts (P : Matrix) (B : Edge → Nat → Prop) : Prop where
  base : ∀ e, B e 0
  finish : ∀ e k, 0 < P e → B e k → k + P e < 8
  disjoint : ∀ e f, Meet e f → 0 < P e → 0 < P f →
    Before P B e f ∨ Before P B f e

theorem greatest_cut (Q : Nat → Prop) (h : Q 0) (n : Nat) :
    ∃ k, Q k ∧ k ≤ n ∧ ∀ t, t ≤ n → Q t → t ≤ k := by
  induction n with
  | zero => exact ⟨0, h, Nat.le_refl 0, fun _ h _ => h⟩
  | succ n ih =>
    by_cases b : Q (n+1)
    · exact ⟨n+1,b,Nat.le_refl _,fun _ h _ => h⟩
    · obtain ⟨k,a,c,d⟩ := ih
      refine ⟨k,a,by omega,?_⟩
      intro t ht qt
      have hn : t ≠ n + 1 := fun e => b (e ▸ qt)
      exact d t (by omega) qt

theorem round_cuts {P B} (h : ShortCuts P B) : ∃ s, Seven P s := by
  let aux := fun e => greatest_cut (B e) (h.base e) 7
  let s := fun e => Classical.choose (aux e)
  have hs : ∀ e, B e (s e) ∧ s e ≤ 7 ∧ ∀ t, t ≤ 7 → B e t → t ≤ s e :=
    fun e => Classical.choose_spec (aux e)
  have fin : ∀ e, 0 < P e → s e + P e ≤ 7 :=
    fun e he => Nat.le_of_lt_succ (h.finish e (s e) he (hs e).1)
  have next : ∀ e f, 0 < P e → Before P B e f → s e + P e ≤ s f :=
    fun e f he a => (hs f).2.2 _ (fin e he) (a _ (hs e).1)
  refine ⟨s,fin,?_⟩
  intro e f m he hf
  exact (h.disjoint e f m he hf).imp (next e f he) (next f e hf)

/- A conventional schedule with nonnegative starts of common denominator d. -/
structure Short (P : Matrix) (d : Nat) (x : Edge → Nat) : Prop where
  positive : 0 < d
  finish : ∀ e, 0 < P e → x e + P e * d < 8*d
  disjoint : ∀ e f, Meet e f → 0 < P e → 0 < P f →
    Apart (x e) (P e * d) (x f) (P f * d)

theorem rational_cuts {P d x} (h : Short P d x) :
    ShortCuts P (fun e k => k*d ≤ x e) := by
  have move : ∀ e f, x e + P e * d ≤ x f →
      Before P (fun a k => k*d ≤ x a) e f := by
    intro e f he k hk
    change (k + P e)*d ≤ x f
    rw [Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add_right hk _) he
  refine ⟨fun _ => by simp,?_,?_⟩
  · intro e k he hk
    have a : (k + P e)*d < 8*d := by
      rw [Nat.add_mul]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hk _) (h.finish e he)
    exact Nat.lt_of_mul_lt_mul_right a
  · intro e f m he hf
    exact (h.disjoint e f m he hf).imp (move e f) (move f e)

/- Structural witnesses in the weighted bipartite graph. A StarAt
describes two edges, each incident to the same center. -/
def StarAt (P : Matrix) (x y : Edge) : Prop := P x = 3 ∧ P y = 3 ∧ Meet x y
def LeafAt (P : Matrix) (x : Edge) : Prop := ∃ y, StarAt P x y
def LinkAt (P : Matrix) (n : Nat) (x y u : Edge) : Prop :=
  P u = n ∧ P x = 3 ∧ P y = 3 ∧ Meet u x ∧ Meet u y
def Three (a b c : Edge) : Prop := Meet a b ∧ Meet b c ∧ Meet a c

inductive Route (P : Matrix) (root : Edge) : Edge → Bool → Prop where
  | source (h : LeafAt P root) : Route P root root true
  | turn {x y r} (a : Route P root x r) (h : StarAt P x y) : Route P root y (!r)
  | main {x y r t} (a : Route P root x r) (hy : LeafAt P y) (h : LinkAt P 2 x y t) :
      Route P root y r
  | extend {u x y z r a b c}
      (hx : Route P root x r) (hy : Route P root y r) (hz : Route P root z r)
      (hu : LeafAt P u) (ha : LinkAt P 1 u x a) (hb : LinkAt P 1 u y b)
      (hc : LinkAt P 1 u z c) (hd : Three a b c) : Route P root u r

def FeedAt (P : Matrix) (root : Edge) (r : Bool) (x t : Edge) : Prop :=
  ∃ y z a b, Route P root y r ∧ Route P root z r ∧
    LinkAt P 1 x y a ∧ LinkAt P 1 x z b ∧ Three t a b

def JoinAt (P : Matrix) (root : Edge) (r : Bool) (x y : Edge) : Prop :=
  ∃ t, LinkAt P 1 x y t ∧ FeedAt P root r x t ∧ FeedAt P root r y t

def GridAt (P : Matrix) (root : Edge) (r : Bool) (x y : Edge) : Prop :=
  ∃ e f a b c d, Route P root e r ∧ Route P root f r ∧
    LinkAt P 1 e x a ∧ LinkAt P 1 e y b ∧ LinkAt P 1 f x c ∧ LinkAt P 1 f y d ∧
    Meet a b ∧ Meet c d ∧ Meet a c ∧ Meet b d

def OccursAt (P : Matrix) (root i o : Edge) : Prop :=
  ∃ i1 o1 i2 o2 i3 o3,
    StarAt P i o ∧ StarAt P i1 o1 ∧ StarAt P i2 o2 ∧ StarAt P i3 o3 ∧
    JoinAt P root false o i1 ∧ JoinAt P root true o1 i2 ∧ JoinAt P root false o2 i3 ∧
    GridAt P root true o1 o3 ∧ GridAt P root false i1 i3

def EndAt (P : Matrix) (root f : Edge) : Prop :=
  ∃ a b c d e, OccursAt P root b a ∧
    P c = 2 ∧ P d = 4 ∧ P e = 2 ∧ P f = 2 ∧
    Meet b c ∧ Meet c d ∧ Meet d e ∧ Meet e f

def Contains {V C : Type} (P : Matrix) (i j k : C → V) : Prop :=
  ∃ root : V → Edge, ∀ t, ∃ x y z,
    EndAt P (root (i t)) x ∧ EndAt P (root (j t)) y ∧ EndAt P (root (k t)) z ∧
    Three x y z

namespace Seven
variable {P : Matrix} {s : Edge → Nat} (h : Seven P s)
include h

theorem doneBy {x : Edge} {a : Nat} (ha : P x = a) (pa : 0 < a := by decide) :
    s x + a ≤ 7 := ha ▸ h.finish x (ha.symm ▸ pa)

theorem apart {x y : Edge} {a b : Nat} (m : Meet x y) (ha : P x = a) (hb : P y = b)
    (pa : 0 < a := by decide) (pb : 0 < b := by decide) : Apart (s x) a (s y) b := by
  rw [← ha,← hb]
  exact h.disjoint x y m (ha.symm ▸ pa) (hb.symm ▸ pb)

theorem star {x y} (u : StarAt P x y) : Star (s x) (s y) :=
  ⟨h.doneBy u.1,h.doneBy u.2.1,h.apart u.2.2 u.1 u.2.1⟩

theorem leaf {x} (u : LeafAt P x) : Leaf (s x) := by
  obtain ⟨y,t⟩ := u
  exact (star_shape (h.star t)).1

theorem link {x y u n} (a : LinkAt P n x y u) (pos : 0 < n := by decide) :
    Link n (s x) (s y) (s u) :=
  ⟨h.doneBy a.1 pos,h.apart a.2.2.2.1 a.1 a.2.1 pos,
    h.apart a.2.2.2.2 a.1 a.2.2.1 pos⟩

theorem diff {a b} (ha : P a = 1) (hb : P b = 1) (m : Meet a b) : s a ≠ s b := by
  have x := h.apart m ha hb
  unfold Apart at x
  omega

theorem three {a b c} (ha : P a = 1) (hb : P b = 1) (hc : P c = 1)
    (u : Three a b c) : Distinct (s a) (s b) (s c) :=
  ⟨h.diff ha hb u.1,h.diff hb hc u.2.1,h.diff ha hc u.2.2⟩

theorem route {root x r} (a : Route P root x r) : Wire (s root) (s x) r := by
  induction a with
  | source z => exact .source (h.leaf z)
  | turn _ st ih => exact .turn ih (h.star st)
  | main _ l t ih => exact .main ih (h.leaf l) (h.link t)
  | extend _ _ _ u a b c d ix iy iz =>
    exact .extend ix iy iz (h.leaf u) (h.link a) (h.link b) (h.link c)
      (h.three a.1 b.1 c.1 d)

theorem feed {root r x t} (ht : P t = 1) (u : FeedAt P root r x t) :
    Fed (s root) r (s x) (s t) := by
  obtain ⟨y,z,a,b,ry,rz,la,lb,d⟩ := u
  exact ⟨s y,s z,s a,s b,h.route ry,h.route rz,h.link la,h.link lb,h.three ht la.1 lb.1 d⟩

theorem join {root r x y} (u : JoinAt P root r x y) : Join (s root) r (s x) (s y) := by
  obtain ⟨t,ht,f,g⟩ := u
  exact ⟨s t,h.link ht,h.feed ht.1 f,h.feed ht.1 g⟩

theorem grid {root r x y} (u : GridAt P root r x y) :
    Grid (Supplies (s root) r) (s x) (s y) := by
  obtain ⟨e,f,a,b,c,d,re,rf,la,lb,lc,ld,m,n,o,p⟩ := u
  exact ⟨s e,s f,s a,s b,s c,s d,h.route re,h.route rf,h.link la,h.link lb,h.link lc,
    h.link ld,h.diff la.1 lb.1 m,h.diff lc.1 ld.1 n,h.diff la.1 lc.1 o,h.diff lb.1 ld.1 p⟩

theorem occurrence {root i o} (u : OccursAt P root i o) : Occurrence (s root) (s i) (s o) := by
  obtain ⟨a,b,c,d,e,f,s0,s1,s2,s3,t0,t1,t2,g1,g2⟩ := u
  exact ⟨s a,s b,s c,s d,s e,s f,h.star s0,h.star s1,h.star s2,h.star s3,
    h.join t0,h.join t1,h.join t2,h.grid g1,h.grid g2⟩

theorem readout {root f} (u : EndAt P root f) : P f = 2 ∧ Readout (s root) (s f) := by
  obtain ⟨a,b,c,d,e,oc,pc,pd,pe,pf,m,n,o,p⟩ := u
  have h0 := h.occurrence oc
  obtain ⟨_,_,_,_,_,_,st,_⟩ := oc
  have st' := h.star st
  exact ⟨pf,s a,s b,s c,s d,s e,h0,st'.2.1,st'.1,h.doneBy pc,h.doneBy pd,h.doneBy pe,
    h.doneBy pf,(star_symm st').2.2,h.apart m st.1 pc,h.apart n pc pd,
    h.apart o pd pe,h.apart p pe pf⟩

theorem project {V C : Type} {i j k : C → V} (u : Contains P i j k) : ThroughSeven i j k := by
  obtain ⟨root,hu⟩ := u
  refine ⟨fun v => s (root v),?_⟩
  intro t
  obtain ⟨x,y,z,a,b,c,m,n,o⟩ := hu t
  obtain ⟨px,rx⟩ := h.readout a
  obtain ⟨py,ry⟩ := h.readout b
  obtain ⟨pz,rz⟩ := h.readout c
  exact ⟨s x,s y,s z,rx,ry,rz,h.apart m px py,h.apart n py pz,h.apart o px pz⟩

end Seven

theorem soundness_cuts {V C : Type} {P B} {i j k : C → V}
    (g : Contains P i j k) (h : ShortCuts P B) : Sat i j k := by
  obtain ⟨_,hs⟩ := round_cuts h
  exact extract_assignment (hs.project g)

theorem soundness {V C : Type} {P d x} {i j k : C → V}
    (g : Contains P i j k) (h : Short P d x) : Sat i j k :=
  soundness_cuts g (rational_cuts h)

end FlowShop.OpenShop.Global
