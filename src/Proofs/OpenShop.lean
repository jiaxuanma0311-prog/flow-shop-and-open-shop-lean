import Std

/-!
Section 9 of flow-shop-en.tex. An edge is represented by its nonnegative
integral start time. Coincident endpoints impose half-open disjointness.
The results below concern the schedule constraints at the indicated
subgraphs. Full graph assembly is outside this file's scope.
-/

namespace FlowShop.OpenShop

abbrev Apart (s p t q : Nat) : Prop := s + p ≤ t ∨ t + q ≤ s
abbrev Early (s : Nat) : Prop := s ≤ 1
abbrev Late (s : Nat) : Prop := 3 ≤ s ∧ s ≤ 4
abbrev Leaf (s : Nat) : Prop := Early s ∨ Late s
abbrev Star (s t : Nat) : Prop := s + 3 ≤ 7 ∧ t + 3 ≤ 7 ∧ Apart s 3 t 3
abbrev Link (p s t u : Nat) : Prop :=
  u + p ≤ 7 ∧ Apart u p s 3 ∧ Apart u p t 3
abbrev Distinct (a b c : Nat) : Prop := a ≠ b ∧ b ≠ c ∧ a ≠ c

theorem star_shape {s t : Nat} (h : Star s t) :
    Leaf s ∧ Leaf t ∧ (Early s ↔ ¬ Early t) ∧
    ((Early s ∧ s + 3 ≤ t ∧ Late t) ∨ (Early t ∧ t + 3 ≤ s ∧ Late s)) := by
  unfold Star Apart at h
  unfold Leaf Early Late
  omega

theorem link_symm {p s t u : Nat} (h : Link p s t u) : Link p t s u :=
  ⟨h.1, h.2.2, h.2.1⟩

/- Lemma 11. The linear relations in mixed_slots encode the two
possible slots at each fixed endpoint, even if its neighbors vary. -/
theorem length_two {s t u : Nat} (hs : Leaf s) (ht : Leaf t) (h : Link 2 s t u) :
    Early s ↔ Early t := by
  unfold Leaf Early Late at hs ht
  unfold Link Apart at h
  unfold Early
  omega

theorem mixed_slots {e l u : Nat} (he : Early e) (hl : Late l) (h : Link 1 e l u) :
    (u = 6 ∨ u + 3 * e = 3) ∧ (u = 0 ∨ u + 3 * l = 15) := by
  unfold Early at he
  unfold Late at hl
  unfold Link Apart at h
  omega

theorem forced_six {e l m u v : Nat} (he : Early e) (hl : Late l) (hm : Late m)
    (hu : Link 1 e l u) (hv : Link 1 e m v) (hd : u ≠ v) : u = 6 ∨ v = 6 := by
  have a := (mixed_slots he hl hu).1
  have b := (mixed_slots he hm hv).1
  omega

theorem forced_zero {l e f u v : Nat} (hl : Late l) (he : Early e) (hf : Early f)
    (hu : Link 1 l e u) (hv : Link 1 l f v) (hd : u ≠ v) : u = 0 ∨ v = 0 := by
  have a := (mixed_slots he hl (link_symm hu)).2
  have b := (mixed_slots hf hl (link_symm hv)).2
  omega

theorem at_most_two {s x y z a b c : Nat}
    (hs : Leaf s) (hx : Leaf x) (hy : Leaf y) (hz : Leaf z)
    (ha : Link 1 s x a) (hb : Link 1 s y b) (hc : Link 1 s z c) (hd : Distinct a b c)
    (h1 : Early s ↔ ¬ Early x) (h2 : Early s ↔ ¬ Early y) (h3 : Early s ↔ ¬ Early z) :
    False := by
  rcases hd with ⟨hab, hbc, hac⟩
  rcases hs with he | hl
  · have fx : Late x := hx.resolve_left (h1.mp he)
    have fy : Late y := hy.resolve_left (h2.mp he)
    have fz : Late z := hz.resolve_left (h3.mp he)
    have h4 := forced_six he fx fy ha hb hab
    have h5 := forced_six he fy fz hb hc hbc
    have h6 := forced_six he fx fz ha hc hac
    omega
  · have hn : ¬ Early s := by unfold Late at hl; unfold Early; omega
    have fx : Early x := by
      by_cases h : Early x
      · exact h
      · exact (hn (h1.mpr h)).elim
    have fy : Early y := by
      by_cases h : Early y
      · exact h
      · exact (hn (h2.mpr h)).elim
    have fz : Early z := by
      by_cases h : Early z
      · exact h
      · exact (hn (h3.mpr h)).elim
    have h4 := forced_zero hl fx fy ha hb hab
    have h5 := forced_zero hl fy fz hb hc hbc
    have h6 := forced_zero hl fx fz ha hc hac
    omega

theorem fan {s x y z a b c : Nat}
    (hs : Leaf s) (hx : Leaf x) (hy : Leaf y) (hz : Leaf z)
    (ha : Link 1 s x a) (hb : Link 1 s y b) (hc : Link 1 s z c) (hd : Distinct a b c)
    (hxy : Early x ↔ Early y) (hxz : Early x ↔ Early z) : Early s ↔ Early x := by
  by_cases h : Early s ↔ Early x
  · exact h
  · apply False.elim
    apply at_most_two hs hx hy hz ha hb hc hd
    all_goals unfold Early at *; omega

/- Lemma 12. A Grid is an actual four-edge subgraph: the slots are
pairwise distinct at each of the four vertices, not globally distinct. -/
def Grid (P : Nat → Prop) (x y : Nat) : Prop :=
  ∃ e f a b c d, P e ∧ P f ∧
    Link 1 e x a ∧ Link 1 e y b ∧ Link 1 f x c ∧ Link 1 f y d ∧
    a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ b ≠ d

theorem grid_late {P : Nat → Prop} {x y : Nat}
    (hP : ∀ e, P e → Early e) (hx : Late x) (hy : Late y)
    (g : Grid P x y) : x = 3 ∧ y = 3 := by
  rcases g with ⟨e,f,a,b,c,d,pe,pf,ha,hb,hc,hd,hab,hcd,hac,hbd⟩
  have u := forced_six (hP e pe) hx hy ha hb hab
  have v := forced_six (hP f pf) hx hy hc hd hcd
  have ua := (mixed_slots (hP e pe) hx ha).2
  have ub := (mixed_slots (hP e pe) hy hb).2
  have uc := (mixed_slots (hP f pf) hx hc).2
  have ud := (mixed_slots (hP f pf) hy hd).2
  omega

theorem grid_early {P : Nat → Prop} {x y : Nat}
    (hP : ∀ l, P l → Late l) (hx : Early x) (hy : Early y)
    (g : Grid P x y) : x = 1 ∧ y = 1 := by
  rcases g with ⟨e,f,a,b,c,d,pe,pf,ha,hb,hc,hd,hab,hcd,hac,hbd⟩
  have u := forced_zero (hP e pe) hx hy ha hb hab
  have v := forced_zero (hP f pf) hx hy hc hd hcd
  have ua := (mixed_slots hx (hP e pe) (link_symm ha)).1
  have ub := (mixed_slots hy (hP e pe) (link_symm hb)).1
  have uc := (mixed_slots hx (hP f pf) (link_symm hc)).1
  have ud := (mixed_slots hy (hP f pf) (link_symm hd)).1
  omega

theorem lemma12 {P Q : Nat → Prop} {x y z w : Nat}
    (s : Star x z) (t : Star y w) (hp : ∀ a, P a → Early a) (hq : ∀ a, Q a → Late a)
    (g : Grid P x y) (g' : Grid Q z w) : Early x ∨ Early y := by
  by_cases ex : Early x
  · exact Or.inl ex
  by_cases ey : Early y
  · exact Or.inr ey
  have lx := (star_shape s).1.resolve_left ex
  have ly := (star_shape t).1.resolve_left ey
  have ez : Early z := by unfold Star Apart at s; unfold Late at lx; unfold Early; omega
  have ew : Early w := by unfold Star Apart at t; unfold Late at ly; unfold Early; omega
  have a := (grid_late hp lx ly g).1
  have b := (grid_early hq ez ew g').1
  unfold Star Apart at s
  omega

/- The initial star entry is the sign of its variable. Propagation
is inductive, with no restriction on the number of main or extension
stars. No rule asserts the desired designation at the destination. -/
def Expected (root : Nat) (ref : Bool) : Prop :=
  if ref then Early root else ¬ Early root

inductive Wire (root : Nat) : Nat → Bool → Prop where
  | source (h : Leaf root) : Wire root root true
  | turn {x y r} (a : Wire root x r) (h : Star x y) : Wire root y (!r)
  | main {x y r t} (a : Wire root x r) (hy : Leaf y) (h : Link 2 x y t) :
      Wire root y r
  | extend {s x y z r a b c}
      (hx : Wire root x r) (hy : Wire root y r) (hz : Wire root z r)
      (hs : Leaf s) (ha : Link 1 s x a) (hb : Link 1 s y b)
      (hc : Link 1 s z c) (hd : Distinct a b c) : Wire root s r

theorem wire_correct {root x r} (h : Wire root x r) :
    Leaf x ∧ (Early x ↔ Expected root r) := by
  induction h with
  | source h => exact ⟨h, by simp [Expected]⟩
  | @turn x y r _ h ih =>
    have hu := (star_shape h).2.2.1
    have hx := ih.2
    refine ⟨(star_shape h).2.1, ?_⟩
    cases r <;> simp [Expected,Early] at hx hu ⊢ <;> omega
  | main _ hy h ih =>
    exact ⟨hy, (length_two ih.1 hy h).symm.trans ih.2⟩
  | extend _ _ _ hs ha hb hc hd ix iy iz =>
    have hh := fan hs ix.1 iy.1 iz.1 ha hb hc hd
      (ix.2.trans iy.2.symm) (ix.2.trans iz.2.symm)
    exact ⟨hs, hh.trans ix.2⟩

def Supplies (root : Nat) (r : Bool) (u : Nat) := Wire root u r

def Fed (root : Nat) (r : Bool) (x t : Nat) : Prop :=
  ∃ y z a b, Wire root y r ∧ Wire root z r ∧
    Link 1 x y a ∧ Link 1 x z b ∧ Distinct t a b

def Join (root : Nat) (r : Bool) (x y : Nat) : Prop :=
  ∃ t, Link 1 x y t ∧ Fed root r x t ∧ Fed root r y t

theorem fed_correct {x y t root r}
    (hx : Leaf x) (hy : Leaf y) (h : Link 1 x y t) (f : Fed root r x t)
    (ey : Early y ↔ Expected root r) : Early x ↔ Expected root r := by
  rcases f with ⟨z,w,a,b,hz,hw,ha,hb,hd⟩
  have u := wire_correct hz
  have v := wire_correct hw
  exact (fan hx hy u.1 v.1 h ha hb hd (ey.trans u.2.symm)
    (ey.trans v.2.symm)).trans ey

theorem join_correct {x y root r} (hx : Leaf x) (hy : Leaf y) (h : Join root r x y) :
    Early x ↔ Early y := by
  rcases h with ⟨t,ht,hf,hg⟩
  have hh : (Early x ↔ Expected root r) ↔ (Early y ↔ Expected root r) :=
    ⟨fed_correct hy hx (link_symm ht) hg, fed_correct hx hy ht hf⟩
  cases r <;> simp [Expected,Early] at hh ⊢ <;> omega

theorem wire_early {root r} (hr : Expected root r) :
    ∀ s, Supplies root r s → Early s :=
  fun _ h => (wire_correct h).2.mpr hr

theorem wire_late {root r} (hr : ¬ Expected root r) :
    ∀ s, Supplies root r s → Late s :=
  fun _ h => (wire_correct h).1.resolve_left (fun hs => hr ((wire_correct h).2.mp hs))

theorem star_symm {x y} (h : Star x y) : Star y x := by
  unfold Star Apart at *
  omega

/- Only the first four stars and the two grids on the J side are
needed for decoding. Dropping the unused constraints strengthens
this implication. The fifth star provides the remaining connections. -/
def Occurrence (root i o : Nat) : Prop :=
  ∃ i1 o1 i2 o2 i3 o3,
    Star i o ∧ Star i1 o1 ∧ Star i2 o2 ∧ Star i3 o3 ∧
    Join root false o i1 ∧ Join root true o1 i2 ∧ Join root false o2 i3 ∧
    Grid (Supplies root true) o1 o3 ∧ Grid (Supplies root false) i1 i3

theorem lemma13 {root i o} (h : Occurrence root i o) : Early i ↔ Early root := by
  rcases h with ⟨i1,o1,i2,o2,i3,o3,s0,s1,s2,s3,j0,j1,j2,g1,g2⟩
  have a := (star_shape s0).2.2.1
  have b := (star_shape s1).2.2.1
  have c := (star_shape s2).2.2.1
  have d := (star_shape s3).2.2.1
  have e := join_correct (star_shape s0).2.1 (star_shape s1).1 j0
  have f := join_correct (star_shape s1).2.1 (star_shape s2).1 j1
  have g := join_correct (star_shape s2).2.1 (star_shape s3).1 j2
  by_cases hp : Early root
  · have h1 := lemma12 (star_symm s1) (star_symm s3)
      (wire_early (root := root) (r := true) (by simp [Expected,hp]))
      (wire_late (root := root) (r := false) (by simp [Expected,hp])) g1 g2
    unfold Early at a b c d e f g hp h1 ⊢
    omega
  · have h1 := lemma12 s1 s3
      (wire_early (root := root) (r := false) (by simp [Expected,hp]))
      (wire_late (root := root) (r := true) (by simp [Expected,hp])) g2 g1
    unfold Early at a b c d e f g hp h1 ⊢
    omega

/- Readout. The six arguments after the horizon are start times in
walk order. In particular b is the entry, not the exit, of star R₀. -/
abbrev Six (T a b c d e f : Nat) : Prop :=
  a + 3 ≤ T ∧ b + 3 ≤ T ∧ c + 2 ≤ T ∧ d + 4 ≤ T ∧ e + 2 ≤ T ∧ f + 2 ≤ T ∧
  Apart a 3 b 3 ∧ Apart b 3 c 2 ∧ Apart c 2 d 4 ∧ Apart d 4 e 2 ∧ Apart e 2 f 2

abbrev Clause (x y z : Nat) : Prop := Apart x 2 y 2 ∧ Apart y 2 z 2 ∧ Apart x 2 z 2
abbrev NAE (p q r : Prop) : Prop := ¬ (p ∧ q ∧ r) ∧ ¬ (¬ p ∧ ¬ q ∧ ¬ r)

theorem alternating {a b c d e f : Nat} (h : Six 7 a b c d e f) :
    (Early b →
      b + 3 ≤ a ∧ b + 3 ≤ c ∧ d + 4 ≤ c ∧ d + 4 ≤ e ∧ f + 2 ≤ e ∧ f + 2 ≤ 5) ∧
    (¬ Early b →
      a + 3 ≤ b ∧ c + 2 ≤ b ∧ c + 2 ≤ d ∧ e + 2 ≤ d ∧ e + 2 ≤ f ∧ 2 ≤ f) := by
  unfold Six Apart at h
  unfold Early
  omega

def Readout (root f : Nat) : Prop :=
  ∃ a b c d e, Occurrence root b a ∧ Six 7 a b c d e f

theorem readout_window {root f} (h : Readout root f) :
    (Early root → f + 2 ≤ 5) ∧ (¬ Early root → 2 ≤ f) ∧ f + 2 ≤ 7 := by
  rcases h with ⟨a,b,c,d,e,ho,hp⟩
  have w := alternating hp
  rw [lemma13 ho] at w
  exact ⟨fun he => (w.1 he).2.2.2.2.2,
    fun hn => (w.2 hn).2.2.2.2.2, hp.2.2.2.2.2.1⟩

theorem readout_nae {p q r x y z} (a : Readout p x) (b : Readout q y) (c : Readout r z)
    (d : Clause x y z) : NAE (Early p) (Early q) (Early r) := by
  have hx := readout_window a
  have hy := readout_window b
  have hz := readout_window c
  unfold NAE
  unfold Clause Apart at d
  constructor
  · rintro ⟨u,v,w⟩
    have h1 := hx.1 u
    have h2 := hy.1 v
    have h3 := hz.1 w
    omega
  · rintro ⟨u,v,w⟩
    have h1 := hx.2.1 u
    have h2 := hy.2.1 v
    have h3 := hz.2.1 w
    have ht := hx.2.2
    have hu := hy.2.2
    have hv := hz.2.2
    omega

theorem complement_clause (p q : Prop) [Decidable p] [Decidable q] :
    NAE p p q ↔ (q ↔ ¬p) := by
  by_cases h : p <;> by_cases g : q <;> simp [NAE,h,g]

/- Soundness across arbitrary families of clauses, including repeated
variables. A single function root must be shared across all clauses. -/
def Sat {V C : Type} (i j k : C → V) : Prop :=
  ∃ val : V → Prop, ∀ c, NAE (val (i c)) (val (j c)) (val (k c))

def ThroughSeven {V C : Type} (i j k : C → V) : Prop :=
  ∃ root : V → Nat, ∀ c, ∃ x y z,
    Readout (root (i c)) x ∧ Readout (root (j c)) y ∧
    Readout (root (k c)) z ∧ Clause x y z

theorem extract_assignment {V C : Type} {i j k : C → V} (h : ThroughSeven i j k) :
    Sat i j k := by
  rcases h with ⟨root,h⟩
  refine ⟨fun v => Early (root v), ?_⟩
  intro c
  rcases h c with ⟨x,y,z,a,b,d,e⟩
  exact readout_nae a b d e

/- Explicit schedules for the three paths and the clause vertex.
The first two starts below also agree with the sign assigned to R₀. -/
abbrev AtSix (p : Bool) (x : Nat) :=
  if p then Six 6 3 0 4 0 4 x else Six 6 0 3 0 2 0 x

def readSlots : Bool → Bool → Bool → Nat × Nat × Nat
  | true, true, false => (0,2,4)
  | true, false, true => (0,4,2)
  | false, true, true => (4,0,2)
  | false, false, true => (4,2,0)
  | false, true, false => (4,0,2)
  | true, false, false => (0,4,2)
  | _, _, _ => (0,0,0)

theorem six_slots (p q r : Bool) (h : NAE (p = true) (q = true) (r = true)) :
    let z := readSlots p q r
    AtSix p z.1 ∧ AtSix q z.2.1 ∧ AtSix r z.2.2 ∧ Clause z.1 z.2.1 z.2.2 := by
  cases p <;> cases q <;> cases r <;>
    simp [NAE, readSlots, AtSix, Six, Clause, Apart] at h ⊢

theorem eight_slots :
    Six 8 3 0 4 0 6 0 ∧ Six 8 3 0 4 0 6 2 ∧ Six 8 3 0 4 0 6 4 ∧ Clause 0 2 4 := by
  decide

theorem star_lower {T x y : Nat} (h : Apart x 3 y 3) (a : x + 3 ≤ T) (b : y + 3 ≤ T) :
    6 ≤ T := by
  unfold Apart at h
  omega

/- The other local schedules use one block of three free slots at a
leaf. A main link uses two consecutive free slots and an extension
edge the remaining end slot. A supply grid uses the two matchings. -/
def freeStart (early : Bool) : Nat := if early then 3 else 0
def edgeStart (early : Bool) : Nat := if early then 0 else 3

theorem free_block (p : Bool) :
    edgeStart p + 3 ≤ 6 ∧ freeStart p + 3 ≤ 6 ∧
    Apart (freeStart p) 3 (edgeStart p) 3 ∧
    Apart (edgeStart p) 3 (edgeStart (!p)) 3 := by
  cases p <;> decide

theorem spare_slot (p : Bool) (endChoice : Bool) :
    let t := freeStart p
    let u := if endChoice then t else t+2
    let s := if endChoice then t+1 else t
    t ≤ u ∧ u+1 ≤ t+3 ∧ t ≤ s ∧ s+2 ≤ t+3 ∧ Apart u 1 s 2 := by
  cases p <;> cases endChoice <;> decide

theorem matching_slots (p : Bool) :
    let t := freeStart p
    t + 2 + 1 ≤ 6 ∧ Distinct t (t+1) (t+2) ∧ Distinct (t+2) (t+1) t := by
  cases p <;> decide

/- Allocation for a variable of multiplicity k. Links and extension steps
are numbered from zero. Arm 0 starts at the first entry and arm 1 at
the last exit. Odd link indices have early endpoints. -/
def mainIndex (step arm port : Nat) : Nat :=
  4 * step + 2 * port + (step + arm + 1) % 2

theorem main_allocation {k step arm port : Nat} (hs : step < 4*k) (hp : port < 2) :
    mainIndex step arm port < 16*k ∧
    (mainIndex step arm port % 2 = 1 ↔ (step + arm) % 2 = 0) := by
  unfold mainIndex
  omega

theorem main_allocation_injective {s t a b p q : Nat}
    (ha : a < 2) (hb : b < 2) (hp : p < 2) (hq : q < 2)
    (eq : mainIndex s a p = mainIndex t b q) :
    s = t ∧ a = b ∧ p = q := by
  unfold mainIndex at eq
  omega

/- Side 0 is M, side 1 is J. The role is 1 for early and 0 for late.
Each occurrence gets two distinct leaves of each class. -/
def supplyStep (occ port side : Nat) : Nat := 4 * occ + 2 * port + (side + 1) % 2
def supplyArm (side role : Nat) : Nat := (role + side + 1) % 2

theorem supply_allocation {k occ port side role : Nat} (h : occ < k)
    (hp : port < 2) (hs : side < 2) (hr : role < 2) :
    let s := supplyStep occ port side
    let a := supplyArm side role
    s < 4*k ∧ a < 2 ∧ (s+1)%2 = side ∧ (s+a)%2 = role := by
  dsimp [supplyStep,supplyArm]
  omega

theorem supply_allocation_injective {i j p q x y u v : Nat}
    (hp : p < 2) (hq : q < 2) (hx : x < 2) (hy : y < 2) (hu : u < 2) (hv : v < 2)
    (step : supplyStep i p x = supplyStep j q y) (arm : supplyArm x u = supplyArm y v) :
    i = j ∧ p = q ∧ x = y ∧ u = v := by
  unfold supplyStep at step
  unfold supplyArm at arm
  omega

/- The converse direction below constructs a witness to all the local
constraints from a common assignment. Distinct vertices can have equal
start times, so no vertex identities are inferred from these witnesses. -/
theorem canonical_interfaces {root x r} (h : Wire root x r) (hx : x = 0 ∨ x = 3) :
    Join root r x x ∧ Grid (Supplies root r) x x := by
  let t := 3 - x
  have l0 : Link 1 x x t := by unfold Link Apart; dsimp [t]; omega
  have l1 : Link 1 x x (t + 1) := by unfold Link Apart; dsimp [t]; omega
  have l2 : Link 1 x x (t + 2) := by unfold Link Apart; dsimp [t]; omega
  have f : Fed root r x (t + 1) :=
    ⟨x,x,t,t+2,h,h,l0,l2,by unfold Distinct; omega⟩
  exact ⟨⟨t+1,l1,f,f⟩,
    ⟨x,x,t,t+2,t+2,t,h,h,l0,l2,l2,l0,by omega,by omega,by omega,by omega⟩⟩

theorem canonical_occurrence (p : Bool) :
    Occurrence (edgeStart p) (edgeStart p) (edgeStart (!p)) := by
  have a : edgeStart p = 0 ∨ edgeStart p = 3 := by cases p <;> decide
  have b : edgeStart (!p) = 0 ∨ edgeStart (!p) = 3 := by cases p <;> decide
  have s : Star (edgeStart p) (edgeStart (!p)) := by cases p <;> decide
  have u := Wire.source (root := edgeStart p) (star_shape s).1
  have v : Wire (edgeStart p) (edgeStart (!p)) false := Wire.turn u s
  have ha := canonical_interfaces u a
  have hb := canonical_interfaces v b
  exact ⟨edgeStart (!p),edgeStart p,edgeStart p,edgeStart (!p),edgeStart (!p),edgeStart p,
    s,star_symm s,s,star_symm s,hb.1,ha.1,hb.1,ha.2,hb.2⟩

theorem six_to_seven {a b c d e f} (h : Six 6 a b c d e f) :
    Six 7 a b c d e f := by
  rcases h with ⟨ha,hb,hc,hd,he,hf,links⟩
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,links⟩

theorem canonical_readout {p x} (h : AtSix p x) : Readout (edgeStart p) x := by
  cases p with
  | true => exact ⟨3,0,4,0,4,canonical_occurrence true,six_to_seven h⟩
  | false => exact ⟨0,3,0,2,0,canonical_occurrence false,six_to_seven h⟩

theorem local_equivalence {V C : Type} (i j k : C → V) :
    ThroughSeven i j k ↔ Sat i j k := by
  classical
  refine ⟨extract_assignment, ?_⟩
  rintro ⟨val,h⟩
  let p : V → Bool := fun v => decide (val v)
  refine ⟨fun v => edgeStart (p v), ?_⟩
  intro c
  have hv : NAE (p (i c) = true) (p (j c) = true) (p (k c) = true) := by
    simpa [p] using h c
  let z := readSlots (p (i c)) (p (j c)) (p (k c))
  have hz := six_slots _ _ _ hv
  exact ⟨z.1,z.2.1,z.2.2,canonical_readout hz.1,canonical_readout hz.2.1,
    canonical_readout hz.2.2.1,hz.2.2.2⟩

/- Times with a common denominator. Only edge lengths are integral. -/
theorem floor_order {d x y p : Nat} (hd : 0 < d) (h : x + p * d ≤ y) :
    x / d + p ≤ y / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.div_mul_le_self x d) _) h

theorem floor_under_eight {d x p : Nat} (hd : 0 < d) (h : x + p * d < 8 * d) :
    x / d + p ≤ 7 := by
  have h1 := floor_order hd (Nat.le_refl (x + p * d))
  have h2 := (Nat.div_lt_iff_lt_mul hd).mpr h
  omega

/- Balancing by the six copies, indexed by side and a residue modulo 3. -/
theorem copy_statistics {load degree : Nat} (a : 3 ≤ load) (b : load ≤ 6)
    (c : 2 ≤ load - degree) :
    6 - load ≤ 3 ∧ load + (6 - load) = 6 ∧ degree + (6 - load) ≤ 4 := by
  omega

theorem matching_mod_three {u v s t : Nat} (a : u < 3) (b : v < 3) (c : s < 3) (d : t < 3) :
    ((u+t)%3 = (v+t)%3 ↔ u = v) ∧ ((u+s)%3 = (u+t)%3 ↔ s = t) := by
  omega

theorem copy_edge_collision {load T : Nat} {free : Nat → Nat}
    (valid : ∀ i, i < 6-load → free i < T)
    (disjoint : ∀ i j, i < 6-load → j < 6-load → free i = free j → i = j)
    {u v s t : Nat} (a : u < 3) (b : v < 3) (c : s < 6-load) (d : t < 6-load)
    (incident : u = v ∨ (u+s)%3 = (v+t)%3)
    (different : u ≠ v ∨ s ≠ t) :
    free s + 1 ≤ T ∧ free t + 1 ≤ T ∧ Apart (free s) 1 (free t) 1 := by
  have x := valid s c
  have y := valid t d
  have z : free s ≠ free t := by
    intro heq
    have eq := disjoint s t c d heq
    have m : (u+t)%3 = (v+t)%3 ↔ u = v := by omega
    subst s
    exact different.elim (fun h => h (incident.elim id m.mp)) (fun h => h rfl)
  unfold Apart
  omega

theorem complete_gap {V C : Type} {i j k : C → V} {opt : Nat}
    (lower : 6 ≤ opt) (upper : opt ≤ 8)
    (yes : Sat i j k → opt ≤ 6)
    (short : opt ≤ 7 → ThroughSeven i j k) :
    (Sat i j k → opt = 6) ∧ (¬ Sat i j k → opt = 8) := by
  constructor
  · intro h
    have u := yes h
    omega
  · intro h
    have n : ¬ opt ≤ 7 := fun hl => h (extract_assignment (short hl))
    omega

theorem factor_four_thirds {opt out : Nat} (h : opt = 6 ∨ opt = 8)
    (lo : opt ≤ out) (ratio : 3 * out < 4 * opt) :
    (out < 8 ↔ opt = 6) ∧ (8 ≤ out ↔ opt = 8) := by
  omega

theorem decode_approximation {V C : Type} {i j k : C → V} {opt out : Nat}
    (lower : 6 ≤ opt) (upper : opt ≤ 8)
    (yes : Sat i j k → opt ≤ 6)
    (short : opt ≤ 7 → ThroughSeven i j k)
    (lo : opt ≤ out) (ratio : 3 * out < 4 * opt) :
    out < 8 ↔ Sat i j k := by
  have h := complete_gap lower upper yes short
  constructor
  · intro t
    exact extract_assignment (short (by omega))
  · intro sat
    have ht := h.1 sat
    exact (factor_four_thirds (Or.inl ht) lo ratio).1.mpr ht

end FlowShop.OpenShop
