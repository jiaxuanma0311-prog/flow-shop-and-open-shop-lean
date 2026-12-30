import JobShop.AssignRows
namespace JS.Assign
open Finset
open scoped Classical
noncomputable section
variable {R B J W I : Type} {d m D M C : ℕ}

lemma union_weight {K Z : ℕ} (t : Finset I) (f : I → Finset R)
    (h : ∀ i ∈ t, (f i).card * Z ≤ K) :
    (t.biUnion f).card * Z ≤ t.card * K := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  exact (sum_le_sum h).trans (by rw [sum_const, smul_eq_mul])

section Counts
variable [Fintype R] [Fintype W] [Nonempty W]

def search (a : R → List W) (X : Finset W) (p : List W) : ℕ → Finset R
  | 0 => X.biUnion fun w => hit a (p ++ [w])
  | t+1 => univ.biUnion fun w => search a X (p ++ [w]) t

theorem search_bound (a : R → List W) (X : Finset W) (bal : Balanced M C a)
    (hc : 0 < C) (t : ℕ) (p : List W) (hp : p.length + t + 1 ≤ 6) :
    (search a X p t).card * (Fintype.card W)^(p.length+1) ≤ X.card * (27*M*C^6) := by
  induction t generalizing p with
  | zero =>
    rw [search]
    apply union_weight
    intro w _
    have h := bal (p ++ [w])
    simp only [List.length_append,List.length_singleton] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc hp))
  | succ t ih =>
    rw [search]
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := W))
    rw [mul_assoc, ← pow_succ, mul_comm (X.card * _), ← card_univ]
    simp only [card_univ]
    have h := union_weight (Z := Fintype.card W ^ (p.length + 1 + 1))
      (K := X.card * (27*M*C^6)) (univ : Finset W)
      (fun w => search a X (p ++ [w]) t) <| by
        intro w _
        simpa using ih (p ++ [w]) (by simp; omega)
    simpa using h

omit [Nonempty W] in
lemma search_mem (a : R → List W) (X : Finset W) {r : R} {w : W}
    (hw : w ∈ X) (p u v : List W) (he : a r = p ++ (u ++ (w :: v))) :
    r ∈ search a X p u.length := by
  induction u generalizing p with
  | nil =>
    simp only [List.length_nil,search]
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,⟨v, by simp [he]⟩⟩⟩
  | cons y u ih =>
    simp only [List.length_cons,search]
    exact mem_biUnion.mpr ⟨y,mem_univ _,ih (p ++ [y]) (by simp [he])⟩

def later (a : R → List W) (X : Finset W) (p : List W) : Finset R :=
  (range 5).biUnion fun t => search a X p t

theorem later_bound (a : R → List W) (X : Finset W) (bal : Balanced M C a)
    (hc : 0 < C) (p : List W) (hp : p.length = 1) :
    (later a X p).card * (Fintype.card W)^2 ≤ 5 * (X.card * (27*M*C^6)) := by
  have h := union_weight (Z := Fintype.card W ^ (p.length+1))
      (K := X.card * (27*M*C^6)) (range 5)
      (fun t => search a X p t) <| by
    intro t ht
    exact search_bound a X bal hc t p (by have := mem_range.mp ht; omega)
  simpa [later,hp] using h

end Counts

section Loads
variable [Fintype R] [Fintype J] [Nonempty J]
variable (read : R → Finset B) [Fintype B] (f : R ⊕ B → Word J d)

def wordrow (r : R) : List (Word J d) :=
  f (.inl r) :: (order read r).map (fun b => f (.inr b))

def holders (w : Word J d) : Finset J := univ.image w

def owned (x : J) : Finset R :=
  univ.filter fun r => x ∈ holders (f (.inl r))

def shared (y : J) : Finset R :=
  univ.filter fun r => ∃ b ∈ read r, y ∈ holders (f (.inr b))

def both (x y : J) : Finset R := owned f x ∩ shared read f y

def compared (x y : J) : Finset (R × B) :=
  univ.filter fun p => p.2 ∈ read p.1 ∧ x ∈ holders (f (.inl p.1)) ∧ y ∈ holders (f (.inr p.2))

def used (read : R → Finset B) (P : Fin m → J → Equiv.Perm J) (f : R ⊕ B → Word J d) (x : J) : Finset B :=
  univ.filter fun b => x ∈ audience read P f (.inr b) ∨
    ∃ r, b ∈ read r ∧ x ∈ audience read P f (.inl r)

def Budget (d C M : ℕ) := d * (27 * M * C ^ 6)

omit [Nonempty J] in
lemma count_touches (y : J) :
    (touches d ({y} : Finset J)).card * Fintype.card J ≤ d * Fintype.card (Word J d) := by
  simpa using touches_size d ({y} : Finset J)

omit [Fintype R] [Nonempty J] in
lemma touch {w : Word J d} {y : J} (h : y ∈ holders w) :
    w ∈ touches d ({y} : Finset J) := by
  simpa [holders,touches] using h

theorem owned_bound (bal : Balanced M C (wordrow read f)) (hc : 0 < C) (x : J) :
    (owned f x).card * Fintype.card J ≤ Budget d C M := by
  let X := touches d ({x} : Finset J)
  have sub : owned f x ⊆ search (wordrow read f) X [] 0 := by
    intro r hr
    have hm := touch (mem_filter.mp hr).2
    rw [search]
    refine mem_biUnion.mpr ⟨_,hm,?_⟩
    simp [hit,wordrow]
  let L := Fintype.card (Word J d)
  have hl : 0 < L := Fintype.card_pos
  have h := search_bound _ X bal hc 0 [] (by simp)
  simp only [List.length_nil,zero_add,pow_one] at h
  have hb := (Nat.mul_le_mul_right _ (card_le_card sub)).trans h
  apply Nat.le_of_mul_le_mul_right _ hl
  calc
    _ = (owned f x).card * L * Fintype.card J := by ring
    _ ≤ X.card * (27*M*C^6) * Fintype.card J := Nat.mul_le_mul_right _ hb
    _ = X.card * Fintype.card J * (27*M*C^6) := by ring
    _ ≤ (d*L) * (27*M*C^6) := Nat.mul_le_mul_right _ (count_touches _)
    _ = _ := by unfold Budget; ring

omit [Nonempty J] in
lemma shared_mem (width : ∀ r, (read r).card ≤ 5) (y : J) {r : R}
    (hr : r ∈ shared read f y) :
    r ∈ later (wordrow read f) (touches d {y}) [f (.inl r)] := by
  obtain ⟨b,hb,hy⟩ := (mem_filter.mp hr).2
  have hb' : b ∈ order read r := List.mem_toFinset.mp (by rw [order_contents]; exact hb)
  obtain ⟨u,v,he⟩ := List.append_of_mem hb'
  have hlen := (order_length read r).le.trans (width r)
  rw [he] at hlen
  simp only [List.length_append,List.length_cons] at hlen
  let g := fun b => f (.inr b)
  exact mem_biUnion.mpr ⟨(u.map g).length,mem_range.mpr (by simp; omega),
    search_mem _ _ (touch hy) _ (u.map g) (v.map g) (by simp [wordrow,he,g])⟩

theorem shared_bound (bal : Balanced M C (wordrow read f)) (hc : 0 < C)
    (width : ∀ r, (read r).card ≤ 5) (y : J) :
    (shared read f y).card * Fintype.card J ≤ 5 * Budget d C M := by
  let X := touches d ({y} : Finset J)
  let L := Fintype.card (Word J d)
  let t (w : Word J d) := later (wordrow read f) X [w]
  have sub : shared read f y ⊆ univ.biUnion t := by
    intro r hr
    exact mem_biUnion.mpr ⟨_,mem_univ _,shared_mem read f width y hr⟩
  have ub := union_weight univ t (fun w _ => later_bound _ X bal hc [w] rfl)
  rw [card_univ] at ub
  have hb := (Nat.mul_le_mul_right _ (card_le_card sub)).trans ub
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L^2 by unfold L; positivity)
  calc
    _ = (shared read f y).card * L^2 * Fintype.card J := by ring
    _ ≤ L * (5*(X.card * (27*M*C^6))) * Fintype.card J := Nat.mul_le_mul_right _ hb
    _ = X.card * Fintype.card J * (L*5*(27*M*C^6)) := by ring
    _ ≤ (d*L) * (L*5*(27*M*C^6)) := Nat.mul_le_mul_right _ (count_touches _)
    _ = _ := by unfold Budget; ring


theorem both_bound (bal : Balanced M C (wordrow read f)) (hc : 0 < C)
    (width : ∀ r, (read r).card ≤ 5) (x y : J) :
    (both read f x y).card * (Fintype.card J)^2 ≤ 5 * d * Budget d C M := by
  let X := touches d ({x} : Finset J)
  let Y := touches d ({y} : Finset J)
  let L := Fintype.card (Word J d)
  let t (w : Word J d) := later (wordrow read f) Y [w]
  have sub : both read f x y ⊆ X.biUnion t := by
    intro r hr
    exact mem_biUnion.mpr ⟨_,touch (mem_filter.mp (mem_inter.mp hr).1).2,
      shared_mem read f width y (mem_inter.mp hr).2⟩
  have ub := union_weight X t (fun w _ => later_bound _ Y bal hc [w] rfl)
  have hb := (Nat.mul_le_mul_right _ (card_le_card sub)).trans ub
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L^2 by unfold L; positivity)
  calc
    _ = (both read f x y).card * L^2 * Fintype.card J ^ 2 := by ring
    _ ≤ X.card * (5*(Y.card * (27*M*C^6))) * Fintype.card J ^ 2 := Nat.mul_le_mul_right _ hb
    _ = (X.card * Fintype.card J) * (Y.card * Fintype.card J) * (5*(27*M*C^6)) := by ring
    _ ≤ (d*L) * (d*L) * (5*(27*M*C^6)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (count_touches _) (count_touches _))
    _ = _ := by unfold Budget; ring

theorem compared_bound (bal : Balanced M C (wordrow read f)) (hc : 0 < C)
    (width : ∀ r, (read r).card ≤ 5) (x y : J) :
    (compared read f x y).card * (Fintype.card J)^2 ≤ 25 * d * Budget d C M := by
  let t (r : R) := (read r).image fun b => (r,b)
  have sub : compared read f x y ⊆ (both read f x y).biUnion t := by
    rintro ⟨r,b⟩ hr
    obtain ⟨hb,hx,hy⟩ := (mem_filter.mp hr).2
    exact mem_biUnion.mpr ⟨r,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,
      mem_filter.mpr ⟨mem_univ _,b,hb,hy⟩⟩,mem_image.mpr ⟨b,hb,rfl⟩⟩
  have count := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun r _ =>
    card_image_le.trans (width r)))
  apply (Nat.mul_le_mul_right _ count).trans
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right 5 (both_bound read f bal hc width x y)).trans
  exact le_of_eq (by ring)
end Loads

section GridLoads
variable [Fintype R] [Fintype B] {g : ℕ} [NeZero g]
variable (read : R → Finset B) (f : R ⊕ B → Word (ZMod g) d)

def answerBits (i j k : Fin m) (x : ZMod g) : Finset B :=
  (univ.filter fun s => job k s = x).biUnion fun s =>
    (compared read f (job i s) (job j s)).image Prod.snd

theorem answerBits_bound (bal : Balanced M C (wordrow read f)) (hc : 0 < C)
    (width : ∀ r, (read r).card ≤ 5) (i j k : Fin m) (x : ZMod g) :
    (answerBits read f i j k x).card * g ≤ 25 * d * Budget d C M := by
  have h := union_weight (K := 25*d*Budget d C M) (Z := g^2)
    (univ.filter fun s => job k s = x)
    (fun s => (compared read f (job i s) (job j s)).image Prod.snd) <| by
      intro s _
      apply (Nat.mul_le_mul_right _ card_image_le).trans
      simpa [ZMod.card] using compared_bound read f bal hc width (job i s) (job j s)
  rw [meetings_count, sq, ← mul_assoc,mul_comm g] at h
  exact Nat.le_of_mul_le_mul_right h (NeZero.pos g)

lemma proxy_appears {i j k : Fin m} (hg : ∃ t, g = 1 + t * m.factorial)
    (h : i ≠ j) (h' : i ≠ k) {r : R} {b : B} (hb : b ∈ read r) (a c : Fin d) :
    delegates hg i j h k (f (.inl r) a) (f (.inr b) c) ∈
      ({y | b ∈ answerBits read f i j k y} : Set (ZMod g)) := by
  obtain ⟨s,⟨hi,hj⟩,_⟩ := meet_unique hg i j h (f (.inl r) a) (f (.inr b) c)
  apply mem_biUnion.mpr
  refine ⟨s,mem_filter.mpr ⟨mem_univ _,?_⟩,mem_image.mpr ⟨(r,b),?_,rfl⟩⟩
  · rw [delegates,dif_neg h',← hi,← hj,transfer_spec]

  · simp only [compared,mem_filter,mem_univ,true_and,holders,mem_image]
    exact ⟨hb,⟨a,hi.symm⟩,⟨c,hj.symm⟩⟩

theorem used_bound (bal : Balanced M C (wordrow read f)) (hc : 0 < C)
    (width : ∀ r, (read r).card ≤ 5) (cover : ∀ b, ∃ r, b ∈ read r)
    {i j : Fin m} (h : i ≠ j) (hg : ∃ t, g = 1 + t * m.factorial) (x : ZMod g) :
    (used read (delegates hg i j h) f x).card * g ≤
      (30 + m*25*d) * Budget d C M := by
  let P := delegates hg i j h
  let left := (owned f x).biUnion read
  let right := (shared read f x).biUnion read
  let more := univ.biUnion fun k => answerBits read f i j k x
  have sub : used read P f x ⊆ left ∪ right ∪ more := by
    intro b hb
    simp only [used,mem_filter,mem_univ,true_and] at hb
    have direct : ∀ c, f (.inr b) c = x → b ∈ right := by
      intro c he
      obtain ⟨r,hr⟩ := cover b
      apply mem_biUnion.mpr
      refine ⟨r,?_,hr⟩
      simp only [shared,mem_filter,mem_univ,true_and,holders,mem_image]
      exact ⟨b,hr,c,he⟩
    rcases hb with hb|⟨r,hr,hb⟩
    · simp only [audience,viewers,posts,mem_biUnion,mem_insert,mem_filter,
        mem_image,mem_univ,true_and] at hb
      obtain ⟨e,he,c,hc⟩ := hb
      rcases he with rfl|⟨r,hr,k,a,rfl⟩
      · exact mem_union_left _ (mem_union_right _ (direct c hc))
      by_cases h' : i = k
      · simp only [P,delegates,dif_pos h',Equiv.refl_apply] at hc
        exact mem_union_left _ (mem_union_right _ (direct c hc))
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨k,mem_univ _,?_⟩
      rw [← hc]
      exact proxy_appears read f hg h h' hr a c
    · apply mem_union_left
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨r,?_,hr⟩
      simpa [owned,holders,audience,viewers,posts] using hb
  have hl : left.card * g ≤ 5 * Budget d C M := by
    apply (Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ 5 (fun r _ => width r))).trans
    rw [mul_comm _ 5,mul_assoc]
    apply Nat.mul_le_mul_left
    simpa [ZMod.card] using owned_bound read f bal hc x
  have hr : right.card * g ≤ 25 * Budget d C M := by
    apply (Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ 5 (fun r _ => width r))).trans
    rw [mul_comm _ 5,mul_assoc]
    have hs := shared_bound read f bal hc width x
    rw [ZMod.card] at hs
    exact (Nat.mul_le_mul_left 5 hs).trans (le_of_eq (by ring))
  have ha : more.card * g ≤ m * (25 * d * Budget d C M) := by
    simpa [more] using union_weight (univ : Finset (Fin m))
      (fun k => answerBits read f i j k x)
      (fun k _ => answerBits_bound read f bal hc width i j k x)
  have hu := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [add_mul,add_mul]
  exact (Nat.add_le_add (Nat.add_le_add hl hr) ha).trans (le_of_eq (by ring))

end GridLoads
end
end JS.Assign
