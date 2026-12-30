import JobShop.Equal
namespace JS
open Finset Overlap
variable {J T : Type} [Fintype J] [DecidableEq J] [DecidableEq T]
variable {q R k D A g C : ℕ}

/-- Integer slots of primary operations, including the operation containing each slot.
    The start field is the integer start of that operation. -/
structure Trace (J T : Type) (q : ℕ) where
  w : Finset (ℕ × J)
  cand : J → ℕ → ℕ
  pass : J → ℕ → ℕ
  recId : J → ℕ → ℕ
  tag : J → ℕ → T
  code : T → Code.OrderOf q
  letter : J → ℕ → Fin q
  rep : J → ℕ → ℕ
  start : J → ℕ → ℕ

namespace Trace
variable (x : Trace J T q)
def op (j : J) (t : ℕ) := (x.letter j t,x.rep j t)
def tr (j : J) (t : ℕ) : Track q := ⟨x.code (x.tag j t),x.letter j,x.rep j⟩
def hit (j : J) (t : ℕ) := (t,j) ∈ x.w
def ends (j : J) (R t : ℕ) := x.start j t + len R q (x.letter j t)

structure Ordered (D A g R C : ℕ) : Prop where
  hor : ∀ e ∈ x.w, e.1 < C
  bc : ∀ j t, x.cand j t < D
  mc : ∀ j, Monotone (x.cand j)
  ba : ∀ j t, x.pass j t < A
  ma : ∀ j, Monotone fun t => x.cand j t*A+x.pass j t
  br : ∀ j t, x.hit j t → x.recId j t < D*A*g
  mr : ∀ j t u, x.hit j t → x.hit j u → t ≤ u → x.recId j t ≤ x.recId j u
  stable : ∀ j t u, x.hit j t → x.hit j u → x.recId j t = x.recId j u → x.tag j t = x.tag j u
  ml : ∀ j t u, x.hit j t → x.hit j u → x.recId j t = x.recId j u → t ≤ u →
    x.code (x.tag j t) (x.letter j t) ≤ x.code (x.tag j t) (x.letter j u)
  bound : ∀ j t, x.hit j t → x.rep j t < R^(x.letter j t).val
  slot : ∀ j t, x.hit j t → x.start j t ≤ t ∧ t < x.ends j R t
  uniq : ∀ j t u, x.hit j t → x.hit j u → x.recId j t = x.recId j u →
    x.op j t = x.op j u → x.start j t = x.start j u
  /-- The first circuit before a later primary contains a unit visit to the machine
      of any specified foreign primary. -/
  probe : ∀ i j t u, i ≠ j → x.hit i t → x.hit j t → x.hit j u → t ≤ u →
    x.recId j t = x.recId j u → x.op j t ≠ x.op j u →
    ∃ p : ℕ, x.ends j R t ≤ p ∧ p+1 ≤ x.start j u ∧
        (p+1 ≤ x.start i t ∨ x.ends i R t ≤ p)

variable {x}
theorem valid (h : x.Ordered D A g R C) (j : J) (s : Finset ℕ)
    (hs : ∀ t ∈ s, x.hit j t) (r : ℕ) (hr : ∀ t ∈ s, x.recId j t = x.recId j r)
    (hit : x.hit j r) : Valid R (x.tr j r) s := by
  refine ⟨?_,fun t ht => h.bound j t (hs t ht),?_⟩
  · intro t ht u hu l
    change x.code (x.tag j r) (x.letter j t) ≤ x.code (x.tag j r) (x.letter j u)
    rw [←h.stable _ _ _ (hs _ ht) hit (hr _ ht)]
    exact h.ml _ _ _ (hs _ ht) (hs _ hu) ((hr _ ht).trans (hr _ hu).symm) l
  intro v hv t ht z
  have sub : v ⊆ Ico (x.start j t) (x.ends j R t) := by
    intro w hw
    have a := hs w (hv hw)
    have b := hs t (hv ht)
    have e : x.op j w = x.op j t := z w hw
    have e' := h.uniq _ _ _ a b ((hr _ (hv hw)).trans (hr _ (hv ht)).symm) e
    have hw' := h.slot _ _ a
    have le : x.letter j w = x.letter j t := congrArg Prod.fst e
    unfold ends at hw'
    rw [e',le] at hw'
    exact mem_Ico.mpr hw'
  simpa [ends,tr] using card_le_card sub

theorem locked (h : x.Ordered D A g R C) (i j : J) (ne : i ≠ j) (s : Finset ℕ)
    (hi : ∀ t ∈ s, x.hit i t) (hj : ∀ t ∈ s, x.hit j t)
    (r : ℕ) (ri : ∀ t ∈ s, x.recId i t = x.recId i r)
    (rj : ∀ t ∈ s, x.recId j t = x.recId j r) : Locks (x.tr i r) (x.tr j r) s := by
  have one (t u) (ht : t ∈ s) (hu : u ∈ s) (e : x.op i t = x.op i u) (l : t ≤ u) :
      x.op j t = x.op j u := by
    by_contra hn
    obtain ⟨p,hp,hp',dis⟩ := h.probe _ _ _ _ ne (hi t ht) (hj t ht) (hj u hu) l
      ((rj _ ht).trans (rj _ hu).symm) hn
    have a := h.slot _ _ (hi _ ht)
    have b := h.slot _ _ (hi _ hu)
    have c := h.slot _ _ (hj _ ht)
    have d := h.slot _ _ (hj _ hu)
    have e' := h.uniq _ _ _ (hi _ ht) (hi _ hu) ((ri _ ht).trans (ri _ hu).symm) e
    have el : x.letter i t = x.letter i u := congrArg Prod.fst e
    unfold ends at a b dis
    rw [e',el] at dis
    omega
  intro t ht u hu e
  rcases le_total t u with l|l
  · exact one t u ht hu e l
  · exact (one u t hu ht e.symm l).symm

def diff (x : Trace J T q) :=
  (clashes x.w).filter fun e => x.tag e.2.1 e.1 ≠ x.tag e.2.2 e.1

def same (x : Trace J T q) :=
  (clashes x.w).filter fun e => x.tag e.2.1 e.1 = x.tag e.2.2 e.1

theorem diffTotal (h : x.Ordered D A g R C) (hR : 1 ≤ R) (hq : q = R*k)
    (hc : ∀ a b, a ≠ b → Code.Apart k (x.code a) (x.code b)) :
    x.diff.card ≤ Fintype.card J ^2 * ((D*A*g+D*A*g)*(3*k*R^(q+1))) := by
  apply (capacity x.diff Prod.snd _ ?_).trans
  · exact Nat.mul_le_mul_right _ (by simpa [sq] using card_le_univ (x.diff.image Prod.snd))
  rintro ⟨i,j⟩ hp
  let s := (x.diff.filter fun e => e.2 = (i,j)).image Prod.fst
  have obs (t) (ht : t ∈ s) :
      x.hit i t ∧ x.hit j t ∧ i ≠ j ∧ x.tag i t ≠ x.tag j t := by
    obtain ⟨⟨a,p⟩,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    change p = (i,j) at h2
    subst p
    have z := mem_filter.mp h1
    have z' := mem_clashes.mp z.1
    exact ⟨z'.1,z'.2.1,z'.2.2,z.2⟩
  have hi t ht := (obs t ht).1
  have hj t ht := (obs t ht).2.1
  rw [timeFiber]
  let f := fun t => (x.recId i t,x.recId j t)
  have pair := rankPairs s (x.recId i) (x.recId j) (D*A*g) (D*A*g)
    (fun _ ht => h.br _ _ (hi _ ht)) (fun _ ht => h.br _ _ (hj _ ht))
    (fun _ ht _ hu l => h.mr _ _ _ (hi _ ht) (hi _ hu) l)
    (fun _ ht _ hu l => h.mr _ _ _ (hj _ ht) (hj _ hu) l)
  apply (capacity s f _ ?_).trans (Nat.mul_le_mul_right _ pair)
  intro a ha
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  let u := s.filter fun t => f t = f r
  have us : u ⊆ s := filter_subset _ _
  have ri t (ht : t ∈ u) : x.recId i t = x.recId i r := congrArg Prod.fst (mem_filter.mp ht).2
  have rj t (ht : t ∈ u) : x.recId j t = x.recId j r := congrArg Prod.snd (mem_filter.mp ht).2
  have a1 t (ht : t ∈ u) := hi t (us ht)
  have a2 t (ht : t ∈ u) := hj t (us ht)
  have ne := (obs r hr).2.2.1
  exact different hR hq (valid h i u a1 r ri (hi _ hr)) (valid h j u a2 r rj (hj _ hr))
    (locked h i j ne u a1 a2 r ri rj) (locked h j i ne.symm u a2 a1 r rj ri)
    (hc _ _ (obs r hr).2.2.2)

/-- The common pass and meeting fix the record once the candidate is fixed. -/
structure Meetings (x : Trace J T q) (edge : (J → ℕ) → Finset (J × J)) : Prop where
  sync : ∀ e ∈ x.same, x.pass e.2.1 e.1 = x.pass e.2.2 e.1
  agree : ∀ e ∈ x.same, ∀ z, z e.2.1 = x.cand e.2.1 e.1 →
    z e.2.2 = x.cand e.2.2 e.1 → e.2 ∈ edge z
  single : ∀ e ∈ x.same, ∀ l ∈ x.same, e.2 = l.2 →
    x.cand e.2.1 e.1 = x.cand l.2.1 l.1 → x.pass e.2.1 e.1 = x.pass l.2.1 l.1 →
    x.recId e.2.1 e.1 = x.recId l.2.1 l.1

theorem sameTotal {b : ℝ} (hb : 0 ≤ b) (h : x.Ordered D A g R C)
    (hA : A = Fintype.card J) (edge : (J → ℕ) → Finset (J × J))
    (hm : x.Meetings edge) (dense : ∀ z, (∀ j, z j < D) → ((edge z).card : ℝ) ≤ b^2) :
    (x.same.card : ℝ) ≤ b * ↑(q*R^(q+1)) * (A * (2*(D:ℝ)*A)) := by
  apply equalTags hb x.cand x.pass hA h.mc h.bc h.ba h.ma x.same hm.sync edge dense hm.agree
  intro u us p hp y r hc
  rcases u.eq_empty_or_nonempty with e|⟨l,hl⟩
  · simp [e]
  have hi (t : ℕ) (ht : t ∈ u.image Prod.fst) :
      x.hit p.1 t ∧ x.recId p.1 t = x.recId p.1 l.1 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    have h' := hm.single e (us he) l (us hl) ((hp e he).trans (hp l hl).symm)
    have hit := (mem_clashes.mp (mem_filter.mp (us he)).1).1
    rw [hp e he,hp l hl] at h'
    rw [hp e he] at hit
    exact ⟨hit,h' ((hc e he).1.trans (hc l hl).1.symm) ((hc e he).2.trans (hc l hl).2.symm)⟩
  have v := valid h p.1 (u.image Prod.fst) (fun t ht => (hi t ht).1) l.1
    (fun t ht => (hi t ht).2) (hi _ (mem_image_of_mem _ hl)).1
  have inj : Set.InjOn Prod.fst ↑u := fun a ha d hd e =>
    Prod.ext e ((hp a ha).trans (hp d hd).symm)
  rw [←card_image_of_injOn inj]
  apply (capacity _ (x.tr p.1 l.1).letter _ ?_).trans
  · exact Nat.mul_le_mul_right _ (by simpa using card_le_univ ((u.image Prod.fst).image
      (x.tr p.1 l.1).letter))
  exact fun c _ => blockCap v _ (filter_subset _ _) c (fun _ ht => (mem_filter.mp ht).2)

end Trace
end JS
