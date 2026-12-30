import JobShop.Code

namespace JS
open Finset
variable {α β : Type}

theorem capacity [DecidableEq β] (s : Finset α) (f : α → β) (n : ℕ)
    (h : ∀ a ∈ s.image f, (s.filter (fun x => f x = a)).card ≤ n) :
    s.card ≤ (s.image f).card * n := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=s.image f)
    (show Set.MapsTo f ↑s ↑(s.image f) from fun x hx => mem_image_of_mem f hx)]
  simpa using sum_le_sum h

theorem capRange (s : Finset α) (f : α → ℕ) (n b : ℕ)
    (hf : ∀ a ∈ s, f a < b)
    (h : ∀ a, (s.filter (fun x => f x = a)).card ≤ n) :
    s.card ≤ b * n := by
  apply (capacity s f n (fun a _ => h a)).trans
  exact Nat.mul_le_mul_right _ (by
    simpa using card_le_card (show s.image f ⊆ range b from
      image_subset_iff.mpr fun x hx => mem_range.mpr (hf x hx)))

/-- On a chain of times, adding the two ranks encodes their pair injectively. -/
theorem rankPairs (s : Finset ℕ) (x y : ℕ → ℕ) (a b : ℕ)
    (hx : ∀ t ∈ s, x t < a) (hy : ∀ t ∈ s, y t < b)
    (mx : MonotoneOn x (s:Set ℕ)) (my : MonotoneOn y (s:Set ℕ)) :
    (s.image (fun t => (x t,y t))).card ≤ a+b := by
  let v := s.image (fun t => (x t,y t))
  have bnd : ∀ p ∈ v, p.1 + p.2 ∈ range (a+b) := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (Nat.add_lt_add (hx t ht) (hy t ht))
  suffices v.card ≤ (range (a+b)).card by simpa [v] using this
  apply card_le_card_of_injOn (fun p => p.1+p.2) bnd
  intro p hp r hr e
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
  simp only [Prod.mk.injEq] at *
  rcases le_total t u with l|l
  · have a1 := mx ht hu l
    have a2 := my ht hu l
    omega
  · have a1 := mx hu ht l
    have a2 := my hu ht l
    omega

namespace Overlap
variable {q R k : ℕ}
def len (R q : ℕ) (c : Fin q) : ℕ := R ^ (q+1-c.val)

theorem work (R : ℕ) (c : Fin q) : R^c.val * len R q c = R^(q+1) := by
  unfold len
  rw [← pow_add, Nat.add_sub_of_le (by omega : c.val ≤ q+1)]

structure Track (q : ℕ) where
  pos : Code.OrderOf q
  letter : ℕ → Fin q
  rep : ℕ → ℕ

def Track.op (x : Track q) (t : ℕ) := (x.letter t,x.rep t)

structure Valid (R : ℕ) (x : Track q) (s : Finset ℕ) : Prop where
  mono : MonotoneOn (fun t => x.pos (x.letter t)) (s : Set ℕ)
  rep_lt : ∀ t ∈ s, x.rep t < R^(x.letter t).val
  cap : ∀ u : Finset ℕ, u ⊆ s → ∀ t ∈ u, (∀ w ∈ u, x.op w = x.op t) →
    u.card ≤ len R q (x.letter t)

def Locks (x y : Track q) (s : Finset ℕ) :=
  ∀ t ∈ s, ∀ u ∈ s, x.op t = x.op u → y.op t = y.op u

variable {s : Finset ℕ} {x y : Track q}

theorem blockCap (vx : Valid R x s) (u : Finset ℕ) (us : u ⊆ s)
    (c : Fin q) (hc : ∀ t ∈ u, x.letter t = c) : u.card ≤ R^(q+1) := by
  rw [← work R c]
  refine capRange u x.rep _ _ (fun a ha => by simpa [hc a ha] using vx.rep_lt a (us ha)) ?_
  intro i
  let v := u.filter (fun t => x.rep t = i)
  change v.card ≤ _
  rcases v.eq_empty_or_nonempty with e|⟨t,ht⟩
  · simp [e]
  have h := mem_filter.mp ht
  rw [← hc t h.1]
  exact vx.cap v ((filter_subset _ _).trans us) t ht (by
    intro w hw
    have h' := mem_filter.mp hw
    simp [Track.op,hc w h'.1,hc t h.1,h'.2,h.2])

theorem common (vx : Valid R x s) (vy : Valid R y s)
    (ha : Code.Apart k x.pos y.pos) :
    (s.filter (fun t => x.letter t = y.letter t)).card ≤ k * R^(q+1) := by
  let u := s.filter (fun t => x.letter t = y.letter t)
  have hu : u ⊆ s := filter_subset _ _
  have hsame : Code.Same x.pos y.pos (u.image x.letter) := by
    intro a h b h'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h'
    have et := (mem_filter.mp ht).2
    have ew := (mem_filter.mp hw).2
    rcases le_total t w with l|l
    · have a := vx.mono (hu ht) (hu hw) l
      have b := vy.mono (hu ht) (hu hw) l
      dsimp only at a b
      rw [← et,← ew] at b
      simp only [lt_iff_le_and_ne, a,b,ne_eq,Equiv.apply_eq_iff_eq,true_and]
    · have a := vx.mono (hu hw) (hu ht) l
      have b := vy.mono (hu hw) (hu ht) l
      dsimp only at a b
      rw [← ew,← et] at b
      exact iff_of_false (not_lt_of_ge a) (not_lt_of_ge b)
  apply (capacity u x.letter (R^(q+1)) (fun c _ =>
    blockCap vx _ ((filter_subset _ _).trans hu) c (fun t ht => (mem_filter.mp ht).2))).trans
  exact Nat.mul_le_mul_right _ (ha _ hsame).le

theorem shorter (hR : 1 ≤ R) (vx : Valid R x s) (vy : Valid R y s) (lk : Locks x y s) :
    R * (s.filter (fun t => x.letter t < y.letter t)).card ≤ q * R^(q+1) := by
  let u := s.filter (fun t => x.letter t < y.letter t)
  have hu : u ⊆ s := filter_subset _ _
  have hf (c : Fin q) :
      R * (u.filter (fun t => x.letter t = c)).card ≤ R^(q+1) := by
    let v := u.filter (fun t => x.letter t = c)
    have hv : v ⊆ s := (filter_subset _ _).trans hu
    have hc (t) (ht : t ∈ v) := (mem_filter.mp ht).2
    rw [← work R c]
    have z : v.card ≤ R^c.val * R^(q-c.val) := by
      apply capRange v x.rep _ _ (fun t ht => by simpa [hc t ht] using vx.rep_lt t (hv ht))
      intro i
      let w := v.filter (fun t => x.rep t = i)
      change w.card ≤ _
      rcases w.eq_empty_or_nonempty with e|⟨t,ht⟩
      · simp [e]
      have a := mem_filter.mp ht
      have b := (mem_filter.mp a.1).1
      have d := (mem_filter.mp b).2
      have lt : c.val < (y.letter t).val := by rw [← hc t a.1]; exact d
      apply (vy.cap w ((filter_subset _ _).trans hv) t ht ?_).trans
      · exact Nat.pow_le_pow_right hR (by omega : q+1-(y.letter t).val ≤ q-c.val)
      intro j hj
      have z' := mem_filter.mp hj
      apply lk _ (hv z'.1) _ (hv a.1)
      simp [Track.op,hc j z'.1,hc t a.1,z'.2,a.2]
    apply (Nat.mul_le_mul_left R z).trans
    unfold len
    rw [show q+1-c.val = q-c.val+1 by omega,pow_succ]
    exact le_of_eq (by ring)
  change R * u.card ≤ _
  rw [card_eq_sum_card_fiberwise (f:=x.letter) (t:=univ) (show Set.MapsTo x.letter ↑u
    ↑(univ : Finset (Fin q)) from fun _ _ => mem_univ _),mul_sum]
  simpa using sum_le_sum (s:=univ) (fun c _ => hf c)

theorem different (hR : 1 ≤ R) (hq : q = R*k) (vx : Valid R x s) (vy : Valid R y s)
    (xy : Locks x y s) (yx : Locks y x s) (ha : Code.Apart k x.pos y.pos) :
    s.card ≤ 3*k*R^(q+1) := by
  have h1 := shorter hR vx vy xy
  have h2 := shorter hR vy vx yx
  rw [show q * R^(q+1) = R * (k*R^(q+1)) by rw [← mul_assoc,← hq]] at h1 h2
  have h3 := common vx vy ha
  have part : s.card = (s.filter (fun t => x.letter t < y.letter t)).card +
      (s.filter (fun t => y.letter t < x.letter t)).card +
      (s.filter (fun t => x.letter t = y.letter t)).card := by
    have ind (p : ℕ → Prop) [DecidablePred p] : (s.filter p).card = ∑ t ∈ s, if p t then (1:ℕ) else 0 := by rw [←sum_filter];simp
    rw [ind,ind,ind,← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _t ∈ s, (1:ℕ) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro i _
        split_ifs <;> omega
  nlinarith [Nat.le_of_mul_le_mul_left h1 hR, Nat.le_of_mul_le_mul_left h2 hR]
end Overlap
end JS
