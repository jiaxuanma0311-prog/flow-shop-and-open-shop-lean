import JobShop.Overlap

namespace JS
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Ordered pairs, so every simultaneous pair is counted twice. -/
def clashes (w : Finset (ℕ × J)) :=
  ((w.image Prod.fst) ×ˢ (univ : Finset (J × J))).filter fun e =>
    (e.1,e.2.1) ∈ w ∧ (e.1,e.2.2) ∈ w ∧ e.2.1 ≠ e.2.2

@[simp] theorem mem_clashes {w : Finset (ℕ × J)} {e : ℕ × J × J} :
    e ∈ clashes w ↔ (e.1,e.2.1) ∈ w ∧ (e.1,e.2.2) ∈ w ∧ e.2.1 ≠ e.2.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_image.mpr ⟨_,h.1,rfl⟩,mem_univ _⟩

theorem packing (w : Finset (ℕ × J)) (C : ℕ) (hor : ∀ e ∈ w, e.1 < C) :
    2*w.card ≤ 2*C + (clashes w).card := by
  have sub : Set.MapsTo (Prod.fst : ℕ × J → ℕ) (w : Set (ℕ × J)) (range C : Set ℕ) := fun e he => mem_range.mpr (hor e he)
  have sub' : Set.MapsTo (Prod.fst : ℕ × J × J → ℕ) (clashes w : Set (ℕ × J × J)) (range C : Set ℕ) :=
    fun e he => mem_range.mpr (hor (e.1,e.2.1) ((mem_clashes (e:=e)).mp he).1)
  have localBound (t : ℕ) : 2*(w.filter fun e => e.1=t).card ≤
      2 + ((clashes w).filter fun e => e.1=t).card := by
    let U := w.filter fun e => e.1=t
    have z : (U.offDiag).card ≤ ((clashes w).filter fun e => e.1=t).card := by
      apply card_le_card_of_injOn (fun e => (t,e.1.2,e.2.2))
      · rintro ⟨⟨a,i⟩,⟨b,j⟩⟩ h
        simp only [U,mem_offDiag,mem_filter] at h
        rcases h with ⟨⟨hi,rfl⟩,⟨hj,rfl⟩,hn⟩
        simp_all only [mem_filter,mem_clashes,Prod.mk.injEq,and_self,not_true_eq_false,
          true_and, and_true]
        exact fun h => hn (by rw [h])
      · rintro ⟨⟨a,i⟩,⟨b,j⟩⟩ h ⟨⟨c,u⟩,⟨d,v⟩⟩ h' eq
        simp only [U,mem_coe,mem_offDiag,mem_filter,Prod.mk.injEq] at h h' eq ⊢
        exact ⟨⟨h.1.2.trans h'.1.2.symm,eq.2.1⟩,⟨h.2.1.2.trans h'.2.1.2.symm,eq.2.2⟩⟩
    rw [offDiag_card] at z
    change 2*U.card ≤ _
    by_cases hn : U.card ≤ 1
    · omega
    · have h' := Nat.sub_le_iff_le_add.mp z
      have ht : 0 ≤ (U.card-2)*(U.card-1) := Nat.zero_le _
      have h1 : U.card-2+2=U.card := by omega
      have h2 : U.card-1+1=U.card := by omega
      nlinarith [congrArg (fun n => n * (U.card-1+1)) h1, congrArg (fun n => U.card * n) h2]
  have h := sum_le_sum (s:=range C) (fun t _ => localBound t)
  rw [←mul_sum,←card_eq_sum_card_fiberwise sub,sum_add_distrib,
    ←card_eq_sum_card_fiberwise sub'] at h
  simpa [mul_comm] using h

/-- Lift an estimate on times to a fiber of triples with fixed jobs. -/
theorem timeFiber (s : Finset (ℕ × J × J)) (p : J × J) :
    (s.filter (fun e => e.2 = p)).card = ((s.filter (fun e => e.2 = p)).image Prod.fst).card := by
  symm
  apply card_image_of_injOn
  exact fun a ha b hb e => Prod.ext e ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

abbrev Key := ℕ × ℕ

def cut (c : J → ℕ → ℕ) (t : ℕ) := ∑ j, c j t
def piece (c a : J → ℕ → ℕ) (j : J) (t : ℕ) := (cut c t,a j t)

theorem sameChoice {c : J → ℕ → ℕ} (mono : ∀ j, Monotone (c j))
    {u v : ℕ} (eq : cut c u = cut c v) (i : J) : c i u = c i v := by
  have z : ∀ t s, t ≤ s → cut c t = cut c s → c i t = c i s := by
    intro t s ts e
    by_contra h
    exact (ne_of_lt (sum_lt_sum (s:=univ) (fun j _ => mono j ts)
      ⟨i,mem_univ _,lt_of_le_of_ne (mono i ts) h⟩)) e
  rcases le_total u v with l|l
  · exact z _ _ l eq
  · exact (z _ _ l eq.symm).symm

theorem cuts (c a : J → ℕ → ℕ) (A D : ℕ) (hA : A = Fintype.card J)
    (mc : ∀ j, Monotone (c j)) (bc : ∀ j t, c j t < D)
    (ba : ∀ j t, a j t < A) (ma : ∀ j, Monotone fun t => c j t*A+a j t)
    (j : J) (w : Finset ℕ) :
    (w.image (piece c a j)).card ≤ 2*D*A := by
  let f := fun t => c j t*A+a j t
  have b1 (t) (_ : t ∈ w) : cut c t < A*D := by
    have h := sum_lt_sum (s:=univ) (fun i _ => (bc i t).le) ⟨j,mem_univ _,bc j t⟩
    simpa [cut,hA] using h
  have b2 (t) (_ : t ∈ w) : f t < D*A := by
    have h := Nat.mul_le_mul_right A (bc j t)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left (ba j t) _).trans_le h
  have mc' : Monotone (cut c) := fun _ _ l => sum_le_sum fun i _ => mc i l
  have h := rankPairs w (cut c) f _ _ b1 b2 (mc'.monotoneOn _) ((ma j).monotoneOn _)
  have e : w.image (piece c a j) =
      (w.image (fun t => (cut c t,f t))).image (fun p => (p.1,p.2%A)) := by
    rw [image_image]
    exact image_congr fun t _ => by simp [piece,Function.comp_def,f,Nat.mod_eq_of_lt (ba j t)]
  rw [e]
  exact card_image_le.trans (h.trans (by ring_nf; exact le_rfl))
end JS
