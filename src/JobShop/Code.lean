import Mathlib.Tactic

/-! Positions of letters, indexed by the letter, not by its position. -/
namespace JS.Code
open Finset
variable {q k : ℕ}
abbrev OrderOf (q : ℕ) := Equiv.Perm (Fin q)

def Same (p r : OrderOf q) (s : Finset (Fin q)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, p a < p b ↔ r a < r b

def Apart (k : ℕ) (p r : OrderOf q) : Prop :=
  ∀ s, Same p r s → s.card < k

private theorem rigid {α : Type} [Fintype α] (rank : α → Fin q)
    (inj : Function.Injective rank) (f : Equiv.Perm α)
    (ord : ∀ a b, rank a < rank b ↔ rank (f a) < rank (f b)) :
    ∀ a, f a = a := by
  classical
  by_contra! h
  obtain ⟨a,ha⟩ := h
  let S := univ.filter (fun x => f x ≠ x)
  obtain ⟨b,hb,hmin⟩ := exists_min_image S rank ⟨a, by simp [S,ha]⟩
  have nb := (mem_filter.mp hb).2
  have p := hmin (f b) (by simp [S, nb])
  have l : rank b < rank (f b) := lt_of_le_of_ne p (fun e => nb (inj e.symm))
  have t : f.symm b ≠ b := fun h => nb (by simpa using (congrArg f h).symm)
  have r := hmin (f.symm b) (by simp [S,Ne.symm t])
  exact (not_lt_of_ge r) ((ord _ _).mpr (by simpa using l))

noncomputable section
open scoped Classical
def bad (p : OrderOf q) (s : Finset (Fin q)) :=
  univ.filter (fun r => Same p r s)

theorem count (p : OrderOf q) (s : Finset (Fin q)) :
    (bad p s).card * s.card.factorial ≤ q.factorial := by
  let F : ↥(bad p s) × Equiv.Perm ↥s → OrderOf q :=
    fun x => (Equiv.Perm.ofSubtype x.2).trans x.1.val
  have hi : Function.Injective F := by
    rintro ⟨⟨r,hr⟩,u⟩ ⟨⟨t,ht⟩,v⟩ eq
    have eq' : (Equiv.Perm.ofSubtype u).trans r = (Equiv.Perm.ofSubtype v).trans t := eq
    have he (a : ↥s) : r (u a) = t (v a) := by
      simpa only [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_coe] using
        DFunLike.congr_fun eq' (a : Fin q)
    have he' (a : ↥s) : r a = t (v (u.symm a)) := by simpa using he (u.symm a)
    have hu : u = v := by
      have fx := rigid (fun a : ↥s => p a) (p.injective.comp Subtype.val_injective)
        (u.symm.trans v) (by
          intro a b
          change p a < p b ↔ p (v (u.symm a)) < p (v (u.symm b))
          rw [(mem_filter.mp hr).2 a a.property b b.property, he', he',
            (mem_filter.mp ht).2 _ (v _).property _ (v _).property])
      ext a : 1
      simpa using (fx (u a)).symm
    subst v
    have rt : r = t := by
      ext a : 1
      obtain ⟨b,rfl⟩ := (Equiv.Perm.ofSubtype u).surjective a
      exact DFunLike.congr_fun eq' b
    subst t
    rfl
  simpa [OrderOf, Fintype.card_perm] using Fintype.card_le_of_injective F hi

theorem fresh (old : Finset (OrderOf q))
    (h : old.card * q.choose k < k.factorial) :
    ∃ r, ∀ p ∈ old, Apart k p r := by
  let W := old ×ˢ (univ : Finset (Fin q)).powersetCard k
  let B := W.biUnion fun a => bad a.1 a.2
  have hB : B.card * k.factorial ≤ old.card * q.choose k * q.factorial := by
    calc
      _ ≤ (∑ a ∈ W, (bad a.1 a.2).card) * k.factorial :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _a ∈ W, q.factorial := by
        rw [sum_mul]
        refine sum_le_sum fun a ha => ?_
        rw [← (mem_powersetCard.mp (mem_product.mp ha).2).2]
        exact count _ _
      _ = _ := by simp [W, card_powersetCard]
  have hlt : B.card < Fintype.card (OrderOf q) := by
    simp only [OrderOf,Fintype.card_perm,Fintype.card_fin]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le k.factorial)
    exact hB.trans_lt (by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos q))
  obtain ⟨r,hr⟩ : ∃ r, r ∉ B := by
    by_contra! hx
    exact (card_lt_iff_ne_univ B).mp hlt (eq_univ_of_forall hx)
  refine ⟨r, fun p hp s hs => ?_⟩
  by_contra! hk
  obtain ⟨t,ht,ct⟩ := exists_subset_card_eq hk
  apply hr
  exact mem_biUnion.mpr ⟨(p,t), mem_product.mpr ⟨hp,mem_powersetCard.mpr
    ⟨subset_univ _,ct⟩⟩,mem_filter.mpr ⟨mem_univ _,fun a ha b hb => hs a (ht ha) b (ht hb)⟩⟩

theorem family {Tag : Type} [Fintype Tag]
    (h : Fintype.card Tag * q.choose k < k.factorial) :
    ∃ code : Tag → OrderOf q, ∀ a b, a ≠ b → Apart k (code a) (code b) := by
  suffices ∀ S : Finset Tag, ∃ code : Tag → OrderOf q,
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Apart k (code a) (code b) by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert t S ht ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨r,hr⟩ := fresh (S.image c) (k:=k)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_image_le.trans (card_le_univ _))) h)
    refine ⟨Function.update c t r, ?_⟩
    intro a ha b hb hn
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · contradiction
    · rw [Function.update_self,Function.update_of_ne (Ne.symm hn)]
      exact fun s hs => hr _ (mem_image_of_mem c hb') s fun x hx y hy => (hs x hx y hy).symm
    · rw [Function.update_self,Function.update_of_ne hn]
      exact hr _ (mem_image_of_mem c ha')
    · rw [Function.update_of_ne (show a ≠ t by rintro rfl; contradiction),
          Function.update_of_ne (show b ≠ t by rintro rfl; contradiction)]
      exact hc a ha' b hb' hn

theorem enough {R K : ℕ} {c : ℝ} (hk : 0 < k) (hq : q = R*k)
    (hc : 0 ≤ c) (tags : (K : ℝ) ≤ c^k)
    (gap : c * (R : ℝ) * Real.exp 1 ^ 2 < k) :
    K * q.choose k < k.factorial := by
  have f : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have a := Real.pow_div_factorial_le_exp k (by positivity) k
  rw [← mul_one (k : ℝ), Real.exp_nat_mul] at a
  rw [mul_one, div_le_iff₀ f] at a
  have ha := pow_le_pow_left₀ (by positivity) a 2
  have hc' := pow_lt_pow_left₀ gap (by positivity) hk.ne'
  have hk' : (0:ℝ) < k := by positivity
  have b : (K : ℝ) * q.choose k < k.factorial := by
    calc
      _ ≤ c^k * ((q:ℝ)^k / k.factorial) :=
        mul_le_mul tags (Nat.choose_le_pow_div _ _) (by positivity) (by positivity)
      _ < _ := by
        rw [← mul_div_assoc, div_lt_iff₀ f, hq, Nat.cast_mul]
        apply lt_of_mul_lt_mul_left _ (show 0 ≤ Real.exp 1 ^ (2*k) by positivity)
        calc
          _ = (c * (R:ℝ) * Real.exp 1 ^ 2)^k * (k:ℝ)^k := by
            rw [pow_mul]; ring
          _ < (k:ℝ)^k * (k:ℝ)^k := mul_lt_mul_of_pos_right hc' (by positivity)
          _ ≤ _ := by convert ha using 1 <;> ring
  exact_mod_cast b
end
end JS.Code
