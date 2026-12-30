import JobShop.AssignAvoid
import JobShop.AssignMeeting

namespace JS.Assign
open Finset
open scoped Classical
noncomputable section
variable {R B J : Type} [Fintype R] [Fintype B] {m d : ℕ}

def slots (R B : Type) [Fintype R] [Fintype B] : List (R ⊕ B) :=
  (univ : Finset R).toList.map Sum.inl ++ (univ : Finset B).toList.map Sum.inr

lemma every (x : R ⊕ B) : x ∈ slots R B := by cases x <;> simp [slots]

lemma unique : (slots R B).Nodup := by
  unfold slots
  rw [List.nodup_append]
  refine ⟨(nodup_toList _).map Sum.inl_injective, (nodup_toList _).map Sum.inr_injective,?_⟩
  intro s hs
  cases s <;> simp_all

lemma bits_later {q : List (R ⊕ B)} {r : R} (hp : q ++ [Sum.inl r] <+: slots R B) (b : B) :
    Sum.inr b ∉ q ++ [Sum.inl r] := by
  let l : List (R ⊕ B) := (univ : Finset R).toList.map Sum.inl
  let t : List (R ⊕ B) := (univ : Finset B).toList.map Sum.inr
  by_cases h : (q ++ [Sum.inl r]).length ≤ l.length
  · intro hb
    have hh : l <+: slots R B := List.prefix_append l t
    have := (subprefix hp hh h).subset hb
    simp [l] at this
  · have hh : l <+: q := subprefix (List.prefix_append l t)
      ((List.prefix_append _ _).trans hp) (by simp at h; omega)
    have hnd := hp.sublist.nodup (unique (R := R) (B := B))
    have hx : Sum.inl r ∉ q := by simpa using (List.nodup_append.mp hnd).2.2
    exact (hx (hh.subset (by simp [l]))).elim

def uses (read : R → Finset B) (r : R) : R ⊕ B → Prop
  | .inl s => s = r
  | .inr b => b ∈ read r

def order (read : R → Finset B) (r : R) : List B :=
  (univ : Finset B).toList.filter fun b => decide (b ∈ read r)

omit [Fintype R] in
lemma order_contents (read : R → Finset B) (r : R) :
    (order read r).toFinset = read r := by ext; simp [order]

omit [Fintype R] in
lemma order_length (read : R → Finset B) (r : R) :
    (order read r).length = (read r).card := by
  exact (List.toFinset_card_of_nodup ((nodup_toList _).filter _)).symm.trans
    (congrArg card (order_contents read r))

lemma order_slots (read : R → Finset B) (r : R) :
    ((slots R B).filter fun x => decide (uses read r x)) =
      Sum.inl r :: (order read r).map Sum.inr := by
  have eq : ((univ : Finset R).toList.filter fun y => decide (y = r)) = [r] := by
    have hn : ((univ : Finset R).toList.filter fun y => decide (y = r)).Nodup :=
      (nodup_toList _).filter _
    generalize he : ((univ : Finset R).toList.filter fun y => decide (y = r)) = l at *
    have hh : ∀ y, y ∈ l ↔ y = r := by intro y; rw [← he]; simp
    cases l with
    | nil => simpa using (hh r).mpr rfl
    | cons x l =>
      have hx := (hh x).mp (by simp)
      subst x
      have hnil : l = [] := List.eq_nil_iff_forall_not_mem.mpr
        fun y hy => (List.nodup_cons.mp hn).1 (((hh y).mp (List.mem_cons_of_mem _ hy)) ▸ hy)
      rw [hnil]
  simp only [slots,List.filter_append,List.filter_map,Function.comp_def,uses,eq,order]
  simp
  congr 2
  funext x
  exact decide_eq_decide.mpr Iff.rfl

def related (relR : R → R → Prop) (relB : B → B → Prop) : R ⊕ B → Finset (R ⊕ B)
  | .inl r => (univ.filter (relR r)).image Sum.inl
  | .inr b => (univ.filter (relB b)).image Sum.inr

def viewers (read : R → Finset B) (P : Fin m → J → Equiv.Perm J)
    (f : R ⊕ B → Word J d) : R ⊕ B → Finset (Equiv.Perm J)
  | .inl _ => {Equiv.refl J}
  | .inr b => insert (Equiv.refl J) <|
      (univ.filter fun r => b ∈ read r).biUnion fun r =>
        univ.biUnion fun k => univ.image fun z => P k (f (.inl r) z)

def audience (read : R → Finset B) (P : Fin m → J → Equiv.Perm J)
    (f : R ⊕ B → Word J d) (x : R ⊕ B) : Finset J :=
  posts (viewers read P f x) (f x)

omit [Fintype B] in
theorem direct_in (read : R → Finset B) (P : Fin m → J → Equiv.Perm J)
    (f : R ⊕ B → Word J d) (x : R ⊕ B) (t : Fin d) :
    f x t ∈ audience read P f x := by
  apply mem_biUnion.mpr
  refine ⟨Equiv.refl J, ?_, mem_image.mpr ⟨t,mem_univ _,rfl⟩⟩
  cases x <;> simp [viewers]

omit [Fintype B] in
theorem proxy_in (read : R → Finset B) (P : Fin m → J → Equiv.Perm J)
    (f : R ⊕ B → Word J d) {r : R} {b : B} (hb : b ∈ read r) (k : Fin m) (i j : Fin d) :
    P k (f (.inl r) i) (f (.inr b) j) ∈ audience read P f (.inr b) := by
  apply mem_biUnion.mpr
  refine ⟨P k (f (.inl r) i),?_,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hb⟩,
    mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩)

omit [Fintype B] in
lemma viewers_size {D : ℕ} (read : R → Finset B)
    (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (P : Fin m → J → Equiv.Perm J) (f : R ⊕ B → Word J d) (x : R ⊕ B) :
    (viewers read P f x).card ≤ D * (m*d) + 1 := by
  cases x with
  | inl r => simp [viewers]
  | inr b =>
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply le_trans _ (Nat.mul_le_mul_right _ (degree b))
    apply card_biUnion_le_card_mul
    intro r _
    apply le_trans _ (show (univ : Finset (Fin m)).card * d ≤ m * d by simp)
    apply card_biUnion_le_card_mul
    intro k _
    exact card_image_le.trans (by simp)

omit [Fintype B] in
theorem audience_size {D : ℕ} (read : R → Finset B)
    (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (P : Fin m → J → Equiv.Perm J) (f : R ⊕ B → Word J d) (x : R ⊕ B) :
    (audience read P f x).card ≤ (D * (m*d) + 1) * d :=
  (posts_size _ _).trans (Nat.mul_le_mul_right _ (viewers_size read degree P f x))


/-- In a copy for i and j, P k x maps a right holder to its delegate in
group k, with the left holder x fixed. The identity is included separately. -/
def Limit (D m d : ℕ) := 2 * (d * (D * ((D*(m*d)+1) * ((D*(m*d)+1)*d))))


def runCopy [Fintype J] {d : ℕ} (M D : ℕ)
    (read : R → Finset B) (relR : R → R → Prop) (relB : B → B → Prop)
    (P : Fin m → J → Equiv.Perm J) (start : R ⊕ B → Word J d) :=
  runLists M D (uses read) (Separated (viewers read P) (related relR relB))
    start (slots R B)

/-- The explicit enumeration length is at most 162 M² per copy. -/
theorem trials_per_copy [Fintype J] {M D : ℕ}
    (read : R → Finset B) (relR : R → R → Prop) (relB : B → B → Prop)
    (P : Fin m → J → Equiv.Perm J) (start : R ⊕ B → Word J d)
    (hd : 0 < D) (hm : 2 * D * (Fintype.card J ^ d) ^ 6 ≤ M)
    (size : Fintype.card R ≤ 27 * M) (width : ∀ r, (read r).card ≤ 5)
    (cover : ∀ b, ∃ r, b ∈ read r) :
    (runCopy M D read relR relB P start).trials ≤ 162 * M^2 := by
  have hB : Fintype.card B ≤ Fintype.card R * 5 := by
    have eq : (univ : Finset R).biUnion read = univ := by
      ext b; simp [cover b]
    simpa [eq] using card_biUnion_le_card_mul univ read 5 (fun r _ => width r)
  have hL : Fintype.card J ^ d ≤ M := by
    apply (Nat.le_self_pow (by decide : 6 ≠ 0) (Fintype.card J ^ d)).trans
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*D)).trans hm
  unfold runCopy
  rw [(trial_count _ _ _ _ _ _).2]
  simp only [slots,List.length_append,List.length_map,length_toList,card_univ,
    Word,Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul (show Fintype.card R + Fintype.card B ≤ 162 * M by omega) hL).trans
    (le_of_eq (by ring))


theorem runCopy_correct [Fintype J] [Nonempty J] {M D : ℕ}
    (read : R → Finset B) (relR : R → R → Prop) (relB : B → B → Prop)
    (P : Fin m → J → Equiv.Perm J) (hd : 0 < D)
    (size : Fintype.card R ≤ 27 * M)
    (width : ∀ r, (read r).card ≤ 5)
    (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (sr : Symmetric relR) (sb : Symmetric relB)
    (dr : ∀ r, (univ.filter (relR r)).card ≤ D)
    (db : ∀ b, (univ.filter (relB b)).card ≤ D)
    (hm : 2 * D * (Fintype.card J ^ d) ^ 6 ≤ M)
    (large : Limit D m d ≤ Fintype.card J) (start : R ⊕ B → Word J d) :
    let f := (runCopy M D read relR relB P start).f
    Balanced M (8*D) (fun r => f (.inl r) :: (order read r).map (fun b => f (.inr b))) ∧
      (∀ r s, r ≠ s → relR r s →
        Disjoint (audience read P f (.inl r)) (audience read P f (.inl s))) ∧
      (∀ b c, b ≠ c → relB b c →
        Disjoint (audience read P f (.inr b)) (audience read P f (.inr c))) := by
  have hm' : 2 * D * (Fintype.card (Word J d))^6 ≤ M := by
    simpa [Word,Fintype.card_fun] using hm
  have width' : ∀ r, ((slots R B).filter fun x => decide (uses read r x)).length ≤ 6 := by
    intro r
    rw [order_slots,List.length_cons,List.length_map,order_length]
    exact Nat.add_le_add_right (width r) _
  have deg' : ∀ x, (extendRows (uses read) x).card ≤ D := by
    rintro (r|b)
    · rw [show extendRows (uses read) (.inl r) = {r} by ext; simp [extendRows,uses,eq_comm], card_singleton]
      exact hd
    · rw [show extendRows (uses read) (.inr b) = (univ.filter fun r => b ∈ read r) by
        ext; simp [extendRows,uses]]
      exact degree b
  let V := viewers (d := d) read P
  let N := related relR relB
  have hs : ∀ x y, y ∈ N x → x ∈ N y := by
    rintro (r|b) (s|c) <;> simp [N,related]
    · exact fun h => sr h
    · exact fun h => sb h
  have hn : ∀ x, (N x).card ≤ D := by
    rintro (r|b)
    · exact card_image_le.trans (dr r)
    · exact card_image_le.trans (db b)
  have init : ∀ f, Separated V N [] f := by simp [Separated]
  letI : DecidableEq (R ⊕ B) := fun _ _ => Classical.propDecidable _
  have step : ∀ (q : List (R ⊕ B)) (x : R ⊕ B), q ++ [x] <+: slots R B →
      ∀ f, Separated V N q f → ∃ bad : Finset (Word J d), 2 * bad.card ≤ Fintype.card (Word J d) ∧
        ∀ w ∉ bad, Separated V N (q ++ [x]) (Function.update f x w) := by
    intro q x hp f hf
    have hx : x ∉ q := by
      simpa using (List.nodup_append.mp (hp.sublist.nodup unique)).2.2
    apply avoidance_step V N hs hn (viewers_size read degree P) large q x hx f hf
    intro w y hy
    cases x with
    | inl r =>
      cases y with
      | inl s => rfl
      | inr b => exact (bits_later hp b hy).elim
    | inr b =>
      cases y <;> simp [V,viewers,Function.update]

  let f := (runCopy M D read relR relB P start).f
  obtain ⟨hf,hbal⟩ := runLists_correct hd hm' size (uses read) (slots R B) unique width' deg'
    (Separated V N) init step start (slots R B) (by simp)
  refine ⟨?_,?_,?_⟩
  · have he : letters (uses read) (slots R B) f =
        (fun r => f (.inl r) :: (order read r).map (fun b => f (.inr b))) := by
      funext r
      simp only [letters,order_slots,List.map_cons,List.map_map,Function.comp_def]
    rw [← he]; exact hbal
  · intro r s hne hrel
    exact hf _ (every (.inl r)) _ (every (.inl s)) (by simpa) (by simp [N,related,hrel])
  · intro b c hne hrel
    exact hf _ (every (.inr b)) _ (every (.inr c)) (by simpa) (by simp [N,related,hrel])

theorem assign [Fintype J] [Nonempty J] {M D : ℕ}
    (read : R → Finset B) (relR : R → R → Prop) (relB : B → B → Prop)
    (P : Fin m → J → Equiv.Perm J) (hd : 0 < D)
    (size : Fintype.card R ≤ 27 * M)
    (width : ∀ r, (read r).card ≤ 5)
    (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (sr : Symmetric relR) (sb : Symmetric relB)
    (dr : ∀ r, (univ.filter (relR r)).card ≤ D)
    (db : ∀ b, (univ.filter (relB b)).card ≤ D)
    (hm : 2 * D * (Fintype.card J ^ d) ^ 6 ≤ M)
    (large : Limit D m d ≤ Fintype.card J) :
    ∃ f : R ⊕ B → Word J d,
      Balanced M (8*D) (fun r => f (.inl r) :: (order read r).map (fun b => f (.inr b))) ∧
      (∀ r s, r ≠ s → relR r s →
        Disjoint (audience read P f (.inl r)) (audience read P f (.inl s))) ∧
      (∀ b c, b ≠ c → relB b c →
        Disjoint (audience read P f (.inr b)) (audience read P f (.inr c))) := by

  let start := fun _ : R ⊕ B => Classical.arbitrary (Word J d)
  exact ⟨_,runCopy_correct read relR relB P hd size width degree sr sb dr db hm large start⟩

variable {g : ℕ} [NeZero g]

def delegates (hg : ∃ t, g = 1 + t * m.factorial) (i j : Fin m) (h : i ≠ j)
    (k : Fin m) (x : ZMod g) : Equiv.Perm (ZMod g) :=
  if h' : i = k then Equiv.refl _ else transfer hg i j k h h' x

omit [Fintype B] in
theorem proxy_meeting (hg : ∃ t, g = 1 + t * m.factorial) {i j k : Fin m}
    (h : i ≠ j) (h' : i ≠ k) (read : R → Finset B)
    (f : R ⊕ B → Word (ZMod g) d) {r : R} {b : B} (hb : b ∈ read r)
    (s : ZMod g × ZMod g) {a c : Fin d} (hi : f (.inl r) a = job i s) (hj : f (.inr b) c = job j s) :
    job k s ∈ audience read (delegates hg i j h) f (.inr b) := by
  have hm := proxy_in read (delegates hg i j h) f hb k a c
  rwa [hi,hj,delegates,dif_neg h',transfer_spec] at hm

end
end JS.Assign
