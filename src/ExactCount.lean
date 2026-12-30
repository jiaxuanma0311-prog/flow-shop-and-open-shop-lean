import JobShop.Code

namespace JS.Code
open Finset
variable {q : ℕ}

/-- Preserving the relative order on s leaves exactly q! / |s|!
permutations. The product form includes the empty subset. -/
theorem count_exact (p : OrderOf q) (s : Finset (Fin q)) :
    (bad p s).card * s.card.factorial = q.factorial := by
  classical
  refine le_antisymm (count p s) ?_
  -- Rank the letters of s by their positions in any given permutation.
  have ranking (r : OrderOf q) : ∃ e : ↥s ≃ Fin s.card,
      ∀ a b : ↥s, e a < e b ↔ r a < r b := by
    let f := r.image (s : Set (Fin q))
    let o := Fintype.orderIsoFinOfCardEq (r '' (s : Set (Fin q)))
      ((Fintype.card_congr f.symm).trans (Fintype.card_coe s))
    exact ⟨f.trans o.symm.toEquiv, fun a b => o.symm.lt_iff_lt (x := f a) (y := f b)⟩
  let forget : ↥(bad p s) × Equiv.Perm ↥s → OrderOf q :=
    fun x => (Equiv.Perm.ofSubtype x.2).symm.trans x.1.val
  have onto : Function.Surjective forget := by
    intro t
    obtain ⟨e,he⟩ := ranking p
    obtain ⟨f,hf⟩ := ranking t
    -- Match equal ranks, changing only the labels in s.
    let u : Equiv.Perm ↥s := e.trans f.symm
    let r : OrderOf q := (Equiv.Perm.ofSubtype u).trans t
    have hr : r ∈ bad p s := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have eq (x : ↥s) : r x = t (u x) := by
        simp only [r, Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_coe]
      intro a ha b hb
      let i : ↥s := ⟨a, ha⟩
      let j : ↥s := ⟨b, hb⟩
      change p i < p j ↔ r i < r j
      rw [eq i, eq j, ← he i j, ← hf (u i) (u j)]
      simp only [u, Equiv.trans_apply, Equiv.apply_symm_apply]
    refine ⟨(⟨r,hr⟩, u), ?_⟩
    ext a : 1
    change t (Equiv.Perm.ofSubtype u ((Equiv.Perm.ofSubtype u).symm a)) = t a
    rw [Equiv.apply_symm_apply]
  simpa [OrderOf, Fintype.card_perm] using Fintype.card_le_of_surjective forget onto

#print axioms count_exact
end JS.Code
