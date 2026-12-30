import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Union

/-! Sequential allocation.  Count prefixes of ordered words including multiplicities,
not sets of indices.  Integer inequalities allow deterministic comparisons. -/
namespace JS.Assign
open Finset
open scoped Classical
noncomputable section
variable {R W S : Type} [Fintype R] [Fintype W] [Nonempty W]

def hit (a : R → List W) (p : List W) : Finset R :=
  univ.filter fun r => p <+: a r

def Balanced (M C : ℕ) (a : R → List W) : Prop :=
  ∀ p : List W, (hit a p).card * Fintype.card W ^ p.length ≤ 27 * M * C ^ p.length

def heavy (M C : ℕ) (a : R → List W) (p : List W) : Finset W :=
  univ.filter fun w => 27 * M * C ^ (p.length+1) ≤
    2 * (hit a (p ++ [w])).card * Fintype.card W ^ (p.length+1)

omit [Fintype W] [Nonempty W] in
lemma subprefix {p q t : List W} (hp : p <+: t) (hq : q <+: t)
    (h : p.length ≤ q.length) : p <+: q := by
  obtain ⟨s, rfl⟩ := hq
  rw [List.prefix_iff_eq_take] at hp ⊢
  rwa [List.take_append_of_le_length h] at hp

omit [Fintype W] [Nonempty W] in
lemma children (a : R → List W) (p : List W) (t : Finset W) :
    ∑ w ∈ t, (hit a (p ++ [w])).card ≤ (hit a p).card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro r hr
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp hr
    exact mem_filter.mpr ⟨mem_univ _, (List.prefix_append _ _).trans (mem_filter.mp hw).2⟩
  · intro x _ y _ h
    apply disjoint_left.mpr
    intro r hx hy
    have hp := subprefix (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp)
    exact h (by simpa using hp.eq_of_length (by simp))

omit [Nonempty W] in
lemma heavy_bound {M C : ℕ} (hm : 0 < M) (hc : 0 < C) {a : R → List W}
    (bal : Balanced M C a) (p : List W) :
    (heavy M C a p).card * C ≤ 2 * Fintype.card W := by
  let t := heavy M C a p
  let L := Fintype.card W
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 27 * M * C ^ p.length by positivity)
  calc
    _ = ∑ _w ∈ t, 27 * M * C ^ (p.length+1) := by
      rw [sum_const, smul_eq_mul, pow_succ]; unfold t; ring
    _ ≤ ∑ w ∈ t, 2 * (hit a (p ++ [w])).card * L ^ (p.length+1) :=
      sum_le_sum fun _ hw => (mem_filter.mp hw).2
    _ = 2 * (∑ w ∈ t, (hit a (p ++ [w])).card) * L ^ (p.length+1) := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ 2 * (hit a p).card * L ^ (p.length+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (children a p t))
    _ = 2 * L * ((hit a p).card * L ^ p.length) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (bal p)

def grow (a : R → List W) (t : Finset R) (w : W) (r : R) : List W :=
  if r ∈ t then a r ++ [w] else a r

omit [Fintype W] [Nonempty W] in
lemma grow_new {a : R → List W} {t : Finset R} {r : R} {w : W} {p : List W}
    (hn : r ∈ hit (grow a t w) p) (ho : r ∉ hit a p) :
    r ∈ t ∧ p = a r ++ [w] := by
  simp [hit] at hn ho
  by_cases h : r ∈ t
  · simp [grow,h] at hn
    refine ⟨h,hn.eq_of_length ?_⟩
    have le := hn.length_le
    have lt : ¬ p.length ≤ (a r).length :=
      fun hl => ho (subprefix hn (List.prefix_append _ _) hl)
    simp only [List.length_append,List.length_singleton] at *
    omega
  · simp [grow,h] at hn
    exact (ho hn).elim

lemma grow_balanced {M C D : ℕ} (hc : 0 < C)
    (hm : 2 * D * (Fintype.card W) ^ 6 ≤ M) {a : R → List W} {t : Finset R}
    (ht : t.card ≤ D) (hlen : ∀ r ∈ t, (a r).length + 1 ≤ 6)
    (bal : Balanced M C a) {w : W}
    (hw : w ∉ t.biUnion (fun r => heavy M C a (a r))) :
    Balanced M C (grow a t w) := by
  intro p
  by_cases sub : hit (grow a t w) p ⊆ hit a p
  · exact le_trans (Nat.mul_le_mul_right _ (card_le_card sub)) (bal p)
  obtain ⟨r,hn,ho⟩ := not_subset.mp sub
  obtain ⟨hr, rfl⟩ := grow_new hn ho
  have hsmall : ¬ 27 * M * C ^ ((a r).length+1) ≤
      2 * (hit a (a r ++ [w])).card * Fintype.card W ^ ((a r).length+1) :=
    fun h => hw <| mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hlen' := Nat.pow_le_pow_right (Fintype.card_pos (α := W)) (hlen r hr)
  have add : 2 * D * (Fintype.card W) ^ ((a r).length+1) ≤ 27 * M * C ^ ((a r).length+1) := by
    refine (Nat.mul_le_mul_left _ hlen').trans (hm.trans ?_)
    exact (show M ≤ 27 * M by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hc))
  have sub' : hit (grow a t w) (a r ++ [w]) ⊆ hit a (a r ++ [w]) ∪ t := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun h => (grow_new hx h).1)
  have count := (card_le_card sub').trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))
  simp only [List.length_append,List.length_singleton]
  apply (Nat.mul_le_mul_right _ count).trans
  rw [Nat.add_mul]
  rw [mul_assoc 2] at hsmall add
  omega

omit [Nonempty W] in
lemma fresh {t : Finset W} (h : t.card < Fintype.card W) : ∃ w, w ∉ t := by
  by_contra! hn
  exact (not_le_of_gt h) (by simpa using card_le_card (show univ ⊆ t from fun x _ => hn x))

lemma choose_word {M D : ℕ} (hd : 0 < D) (hm : 2 * D * (Fintype.card W) ^ 6 ≤ M)
    {a : R → List W} {t : Finset R} (ht : t.card ≤ D)
    (hlen : ∀ r ∈ t, (a r).length + 1 ≤ 6)
    (bal : Balanced M (8*D) a) (bad : Finset W) (hb : 2 * bad.card ≤ Fintype.card W) :
    ∃ w ∉ bad, Balanced M (8*D) (grow a t w) := by
  have hl : 0 < Fintype.card W := Fintype.card_pos
  have hm' : 0 < M := lt_of_lt_of_le (by positivity) hm
  let C := 8*D
  have hc : 0 < C := by unfold C; omega
  let t' := t.biUnion fun r => heavy M C a (a r)
  have h1 : t'.card * C ≤ D * (2 * Fintype.card W) := by
    apply (Nat.mul_le_mul_right C (card_biUnion_le (s := t) (t := fun r => heavy M C a (a r)))).trans
    rw [sum_mul]
    exact (sum_le_sum (fun r _ => heavy_bound hm' hc bal (a r))).trans
      (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ht)
  have h2 : t'.card * 4 ≤ Fintype.card W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by omega)
    unfold C at h1
    nlinarith only [h1]
  have h3 := card_union_le bad t'
  obtain ⟨w,hw⟩ := fresh (t := bad ∪ t') (by omega)
  exact ⟨w,fun h => hw (mem_union_left _ h),
    grow_balanced hc hm ht hlen bal (fun h => hw (mem_union_right _ h))⟩



def letters (uses : R → S → Prop) (q : List S) (f : S → W) (r : R) : List W :=
  (q.filter fun x => decide (uses r x)).map f

def extendRows (uses : R → S → Prop) (x : S) : Finset R :=
  univ.filter fun r => uses r x

omit [Fintype W] [Nonempty W] in
lemma letters_append (uses : R → S → Prop) (q : List S) (f : S → W)
    {x : S} (hx : x ∉ q) (w : W) :
    letters uses (q ++ [x]) (Function.update f x w) =
    grow (letters uses q f) (extendRows uses x) w := by
  funext r
  have he : (q.filter fun y => decide (uses r y)).map (Function.update f x w) =
      (q.filter fun y => decide (uses r y)).map f := by
    apply List.map_congr_left
    intro y hy
    exact Function.update_of_ne (by rintro rfl; exact hx (List.mem_filter.mp hy).1) _ _
  by_cases h : uses r x <;>
    simp [letters, List.filter_append, List.map_append, he, grow, extendRows, h]

/-- There is no need to try arbitrary strings in a balance test. It is enough
to count all the prefixes actually present, including the empty one. -/
def finiteBalance (M C : ℕ) (a : R → List W) : Prop :=
  ∀ r : R, ∀ t ∈ range ((a r).length + 1),
    (hit a ((a r).take t)).card * Fintype.card W ^ t ≤ 27*M*C^t

omit [Nonempty W] in
theorem finite_iff {M C : ℕ} {a : R → List W} :
    finiteBalance M C a ↔ Balanced M C a := by
  constructor
  · intro h p
    by_cases hn : (hit a p).Nonempty
    · obtain ⟨r,hr⟩ := hn
      have hp := (mem_filter.mp hr).2
      have hx := h r p.length (mem_range.mpr (Nat.lt_succ_of_le hp.length_le))
      rwa [← List.prefix_iff_eq_take.mp hp] at hx
    · simp [not_nonempty_iff_eq_empty.mp hn]
  · intro h r t ht
    have hk : t ≤ (a r).length := by have := mem_range.mp ht; omega
    simpa [List.length_take,min_eq_left hk] using h ((a r).take t)

/-- A scan costs one trial per list, including all rejected choices.
The fallback value is unreachable if any choice passes. -/
def scan (entries : List W) (ok : W → Prop) (fallback : W) : W × ℕ :=
  (((entries.filter fun w => decide (ok w)).head?).getD fallback, entries.length)

omit [Nonempty W] [Fintype W] in
lemma scan_ok {entries : List W} {ok : W → Prop} (fallback : W)
    (h : ∃ w ∈ entries, ok w) : ok (scan entries ok fallback).1 := by
  obtain ⟨w,hw,hp⟩ := h
  have ha : w ∈ entries.filter fun x => decide (ok x) := by simp [hw,hp]
  unfold scan
  cases he : (entries.filter fun x => decide (ok x)) with
  | nil => simp [he] at ha
  | cons a t =>
    have hu : a ∈ entries.filter fun x => decide (ok x) := by rw [he]; simp
    exact of_decide_eq_true (List.mem_filter.mp hu).2

structure Partial (S W : Type) where
  done : List S
  f : S → W
  trials : ℕ

def advance (M D : ℕ) (uses : R → S → Prop) (good : List S → (S → W) → Prop)
    (state : Partial S W) (x : S) : Partial S W :=
  let q := state.done ++ [x]
  let ok := fun w => good q (Function.update state.f x w) ∧
    finiteBalance M (8*D) (letters uses q (Function.update state.f x w))
  let r := scan univ.toList ok (state.f x)
  ⟨q, Function.update state.f x r.1, state.trials + r.2⟩

def runLists (M D : ℕ) (uses : R → S → Prop) (good : List S → (S → W) → Prop)
    (start : S → W) (q : List S) : Partial S W :=
  q.foldl (advance M D uses good) ⟨[],start,0⟩

omit [Nonempty W] in
theorem trial_count (M D : ℕ) (uses : R → S → Prop) (good : List S → (S → W) → Prop)
    (start : S → W) (q : List S) :
    (runLists M D uses good start q).done = q ∧
    (runLists M D uses good start q).trials = q.length * Fintype.card W := by
  induction q using List.reverseRecOn with
  | nil => simp [runLists]
  | append_singleton q x ih =>
    rw [show runLists M D uses good start (q ++ [x]) =
      advance M D uses good (runLists M D uses good start q) x by simp [runLists]]
    simp [advance,scan,ih.1,ih.2,add_mul]

/-- At each step the first passing list is retained; no choices are revisited. -/
theorem runLists_correct {M D : ℕ} (hd : 0 < D) (hm : 2 * D * (Fintype.card W) ^ 6 ≤ M)
    (size : Fintype.card R ≤ 27 * M) (uses : R → S → Prop)
    (slots : List S) (nd : slots.Nodup)
    (width : ∀ r, (slots.filter fun x => decide (uses r x)).length ≤ 6)
    (deg : ∀ x, (extendRows uses x).card ≤ D)
    (good : List S → (S → W) → Prop)
    (init : ∀ f, good [] f)
    (step : ∀ (q : List S) (x : S), q ++ [x] <+: slots →
      ∀ f, good q f → ∃ bad : Finset W, 2 * bad.card ≤ Fintype.card W ∧
        ∀ w ∉ bad, good (q ++ [x]) (Function.update f x w))
    (start : S → W) (q : List S) (hp : q <+: slots) :
    good q (runLists M D uses good start q).f ∧
    Balanced M (8*D) (letters uses q (runLists M D uses good start q).f) := by
  induction q using List.reverseRecOn with
  | nil =>
    refine ⟨init _, ?_⟩
    intro p
    cases p with
    | nil => simpa [hit] using size
    | cons w ws =>
      have hz : hit (letters uses [] start) (w :: ws) = ∅ := by
        ext; simp [hit, letters]
      change (hit (letters uses [] start) _).card * _ ≤ _
      simp [hz]
  | append_singleton q x ih =>
    let state := runLists M D uses good start q
    let f := state.f
    obtain ⟨hg,hb⟩ := ih ((List.prefix_append _ _).trans hp)
    obtain ⟨bad, hbad, hstep⟩ := step q x hp f hg
    have hx : x ∉ q := by
      have hnd := hp.sublist.nodup nd
      simpa [List.nodup_append] using (List.nodup_append.mp hnd).2.2
    have hlen : ∀ r ∈ extendRows uses x, (letters uses q f r).length + 1 ≤ 6 := by
      intro r hr
      have h := (hp.sublist.filter (fun y => decide (uses r y))).length_le.trans (width r)
      have u := (mem_filter.mp hr).2
      simpa [letters,List.filter_append,u] using h
    obtain ⟨w, hwb, hw⟩ := choose_word hd hm (deg x) hlen hb bad hbad
    have hdq : state.done = q := (trial_count M D uses good start q).1
    let ok := fun v => good (q++[x]) (Function.update f x v) ∧
      finiteBalance M (8*D) (letters uses (q++[x]) (Function.update f x v))
    have witness : ok w := ⟨hstep w hwb, finite_iff.mpr (by rwa [letters_append uses q f hx])⟩
    have yes := scan_ok (ok := ok) (entries := univ.toList) (f x) ⟨w,by simp,witness⟩
    rw [show runLists M D uses good start (q++[x]) = advance M D uses good state x by
      simp [state,runLists]]
    simp only [advance,hdq]
    exact ⟨yes.1,finite_iff.mp yes.2⟩


/-- Every dependence of a list variable may be shared by up to D rows. The extra
forbidden choices may depend on the entire partial assignment. -/
theorem allocate {M D : ℕ} (hd : 0 < D) (hm : 2 * D * (Fintype.card W) ^ 6 ≤ M)
    (size : Fintype.card R ≤ 27 * M) (uses : R → S → Prop)
    (slots : List S) (nd : slots.Nodup)
    (width : ∀ r, (slots.filter fun x => decide (uses r x)).length ≤ 6)
    (deg : ∀ x, (extendRows uses x).card ≤ D)
    (good : List S → (S → W) → Prop)
    (init : ∀ f, good [] f)
    (step : ∀ (q : List S) (x : S), q ++ [x] <+: slots →
      ∀ f, good q f → ∃ bad : Finset W, 2 * bad.card ≤ Fintype.card W ∧
        ∀ w ∉ bad, good (q ++ [x]) (Function.update f x w)) :
    ∃ f, good slots f ∧ Balanced M (8*D) (letters uses slots f) := by

  let start := fun _ : S => Classical.arbitrary W
  exact ⟨_,runLists_correct hd hm size uses slots nd width deg good init step start slots (by simp)⟩

/-- Uniform row density usable with any fixed ordering of the actual bit lists. -/
theorem density {J : Type} [Fintype J] [Nonempty J] {d b M D : ℕ}
    {a : R → List (Fin d → J)} (bal : Balanced M (8*D) a)
    (hd : 0 < D) (hb : b ≤ 5)
    (rows : Finset R) (row : R → (Fin d → J) × (Fin b → Fin d → J))
    (repr : ∀ r ∈ rows, a r = (row r).1 :: List.ofFn (row r).2)
    (x : (Fin d → J) × (Fin b → Fin d → J)) :
    ((rows.filter fun r => row r = x).card : ℝ) ≤
      ((27 * (8 * D) : ℕ) : ℝ)^6 * M /
        (Fintype.card ((Fin d → J) × (Fin b → Fin d → J)) : ℝ) := by
  let p := x.1 :: List.ofFn x.2
  have sub : (rows.filter fun r => row r = x) ⊆ hit a p := by
    intro r hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    simp [hit, repr _ hr, he, p]
  have plen : p.length = b+1 := by simp [p]
  have bd := (Nat.mul_le_mul_right _ (card_le_card sub)).trans (bal p)
  rw [plen] at bd
  have hpow := Nat.pow_le_pow_right (show 0 < 8*D by omega) (show b+1 ≤ 6 by omega)
  have hb' : 27 * M * (8*D)^(b+1) ≤ (27 * (8*D))^6 * M := by
    apply (Nat.mul_le_mul_left _ hpow).trans
    rw [mul_pow]
    nlinarith only [Nat.zero_le (M * (8*D)^6)]
  have hcard : Fintype.card ((Fin d → J) × (Fin b → Fin d → J)) =
      (Fintype.card (Fin d → J))^(b+1) := by
    rw [Fintype.card_prod,Fintype.card_fun (α := Fin b),Fintype.card_fin,pow_succ,mul_comm]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [hcard]
  exact_mod_cast bd.trans hb'

end
end JS.Assign
