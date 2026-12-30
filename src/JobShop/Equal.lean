import JobShop.Counting
namespace JS
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

theorem allGroups {I : Type} [DecidableEq I] [Fintype I] (grp : J → I)
    (E : Finset (J × J)) (η g : ℝ) (hi : 0 < Fintype.card I)
    (h : ∀ i j, ((E.filter fun p => (grp p.1,grp p.2) = (i,j)).card : ℝ)
        ≤ (η / Fintype.card I)^2 * g^2) :
    (E.card : ℝ) ≤ (η*g)^2 := by
  let f := fun p : J × J => (grp p.1,grp p.2)
  have hv := sum_le_sum (s:=univ) (fun p : I × I => fun _ => h p.1 p.2)
  have z := card_eq_sum_card_fiberwise (f:=f) (s:=E) (t:=univ) (fun _ _ => mem_univ _)
  rw [z,Nat.cast_sum]
  apply hv.trans
  have ip : (0:ℝ) < Fintype.card I := by exact_mod_cast hi
  simp only [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by field_simp;ring)

abbrev Events (J : Type) := Finset (ℕ × J × J)
def byKey (s : Events J) (f : J → ℕ → Key) (b : Key) :=
  s.filter fun e => f e.2.1 e.1 = b
def present (f : J → ℕ → Key) (W : Finset ℕ) (b : Key) :=
  (univ : Finset J).filter fun j => b ∈ W.image (f j)

theorem equalTags {A D V : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (c a : J → ℕ → ℕ) (hA : A = Fintype.card J)
    (mc : ∀ j, Monotone (c j)) (bc : ∀ j t, c j t < D)
    (ba : ∀ j t, a j t < A) (ma : ∀ j, Monotone fun t => c j t*A+a j t)
    (s : Events J)
    (sync : ∀ e ∈ s, a e.2.1 e.1 = a e.2.2 e.1)
    (edge : (J → ℕ) → Finset (J × J))
    (dense : ∀ z, (∀ j, z j < D) → ((edge z).card : ℝ) ≤ b^2)
    (agree : ∀ e ∈ s, ∀ z, z e.2.1 = c e.2.1 e.1 → z e.2.2 = c e.2.2 e.1 → e.2 ∈ edge z)
    (cap : ∀ u : Events J, u ⊆ s → ∀ p : J × J, (∀ e ∈ u, e.2 = p) →
      ∀ y r, (∀ e ∈ u, c p.1 e.1 = y ∧ a p.1 e.1 = r) → u.card ≤ V) :
    (s.card : ℝ) ≤ b * V * (A * (2*(D:ℝ)*A)) := by
  let f := piece c a
  let W := s.image Prod.fst
  let key := fun e : ℕ × J × J => f e.2.1 e.1
  let B := s.image key
  have budget : (∑ k ∈ B, (present f W k).card) ≤ A*(2*D*A) := by
    have h (j : J) : (∑ k ∈ B, if k ∈ W.image (f j) then 1 else 0) ≤ 2*D*A := by
      rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      apply (card_le_card (show (B.filter fun k => k ∈ W.image (f j)) ⊆ W.image (f j)
        from fun _ h => (mem_filter.mp h).2)).trans
      exact cuts c a A D hA mc bc ba ma j W
    have z := sum_le_sum (s:=univ) (fun j _ => h j)
    rw [sum_comm] at z
    simpa [present, ←hA] using z
  have localCap (k : Key) (hk : k ∈ B) :
      ((byKey s f k).card : ℝ) ≤ b * V * (present f W k).card := by
    let u := byKey s f k
    let P := u.image Prod.snd
    let U := present f W k
    obtain ⟨l,hl,el⟩ := mem_image.mp hk
    let z := fun j => c j l.1
    have ef (e) (he : e ∈ u) : key e = k := (mem_filter.mp he).2
    have ec (e) (he : e ∈ u) (j : J) : z j = c j e.1 :=
      sameChoice mc (congrArg Prod.fst (el.trans (ef e he).symm)) j
    have es : u ⊆ s := filter_subset _ _
    have pe : P ⊆ edge z := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      exact agree e (es he) z (ec e he _) (ec e he _)
    have pu : P ⊆ U ×ˢ U := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      have et : e.1 ∈ W := mem_image_of_mem _ (es he)
      have ee : f e.2.2 e.1 = k := by
        rw [←ef e he]; exact Prod.ext rfl (sync _ (es he)).symm
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,et,ef e he⟩⟩,
        mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨_,et,ee⟩⟩⟩
    have pb : (P.card : ℝ) ≤ b*U.card := by
      have z1 : (P.card : ℝ) ≤ (U.card:ℝ)^2 := by
        simpa [card_product,sq] using (Nat.cast_le (α:=ℝ)).mpr (card_le_card pu)
      have z2 := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card pe)).trans (dense z (fun j => bc j _))
      rcases le_total (U.card:ℝ) b with h|h <;> nlinarith
    have v : u.card ≤ P.card*V := by
      apply capacity u Prod.snd
      intro p _
      apply cap _ ((filter_subset _ _).trans es) p (fun e he => (mem_filter.mp he).2) (z p.1) k.2
      intro e he
      obtain ⟨h,e'⟩ := mem_filter.mp he
      subst p
      exact ⟨(ec e h _).symm,congrArg Prod.snd (ef e h)⟩
    apply (Nat.cast_le (α:=ℝ) |>.mpr v).trans
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right pb (by positivity : (0:ℝ) ≤ V)).trans (le_of_eq (by dsimp [U];ring))
  have hsum := card_eq_sum_card_fiberwise (f:=key) (s:=s) (t:=B) (fun _ hx => mem_image_of_mem key hx)
  rw [hsum,Nat.cast_sum]
  apply (sum_le_sum localCap).trans
  rw [←mul_sum,←Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast budget
end JS
