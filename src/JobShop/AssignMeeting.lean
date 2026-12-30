import JobShop.AssignPrefix

/-! The modular incidence grid. Numbering groups from 0 replaces u by u+w. -/
namespace JS.Assign
open Finset
open scoped Classical
noncomputable section
variable {m g : ℕ}

def job (i : Fin m) (s : ZMod g × ZMod g) := s.1 + i.val * s.2

lemma unit_diff (hg : ∃ t, g = 1 + t * m.factorial) {i j : Fin m} (hne : i ≠ j) :
    IsUnit ((i.val : ZMod g) - j.val) := by
  have hm : m.factorial.Coprime g := by
    obtain ⟨t,rfl⟩ := hg
    rw [Nat.coprime_add_mul_right_right]
    simp
  have one : ∀ x y : Fin m, y.val < x.val → IsUnit ((x.val : ZMod g) - y.val) := by
    intro x y h
    rw [← Nat.cast_sub (Nat.le_of_lt h), ZMod.isUnit_iff_coprime]
    exact hm.of_dvd_left (Nat.dvd_factorial (by omega) (by omega))
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with h|h
  · simpa only [neg_sub] using (one j i h).neg
  · exact one i j h

def grid [NeZero g] (hg : ∃ t, g = 1 + t * m.factorial)
    (i j : Fin m) (h : i ≠ j) : Equiv.Perm (ZMod g × ZMod g) :=
  Equiv.ofBijective (fun s => (job i s, job j s)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    rintro ⟨u,w⟩ ⟨v,z⟩ hpair
    have hu := congrArg Prod.fst hpair
    have hv := congrArg Prod.snd hpair
    simp only [job] at hu hv
    have hw : w = z := by
      apply (unit_diff hg h).mul_right_inj.mp
      calc
        _ = (u + i.val * w) - (u + j.val * w) := by ring
        _ = _ := by rw [hu,hv]; ring
    subst z
    exact Prod.ext (add_right_cancel hu) rfl

theorem meet_unique [NeZero g] (hg : ∃ t, g = 1 + t * m.factorial)
    (i j : Fin m) (h : i ≠ j) (x y : ZMod g) :
    ∃! s, job i s = x ∧ job j s = y := by
  let e := grid hg i j h
  exact ⟨e.symm (x,y), Prod.ext_iff.mp (e.apply_symm_apply _),
    fun s hs => e.injective ((Prod.ext hs.1 hs.2).trans (e.apply_symm_apply _).symm)⟩

def transfer [NeZero g] (hg : ∃ t, g = 1 + t * m.factorial)
    (i j k : Fin m) (h : i ≠ j) (h' : i ≠ k) (x : ZMod g) : Equiv.Perm (ZMod g) :=
  let e := grid hg i j h
  let e' := grid hg i k h'
  Equiv.ofBijective (fun y => (e' (e.symm (x,y))).2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro y z hyz
    have hf : ∀ b, (e' (e.symm (x,b))).1 = x :=
      fun b => congrArg Prod.fst (e.apply_symm_apply (x,b))
    exact congrArg Prod.snd (e.symm.injective (e'.injective (Prod.ext
      ((hf _).trans (hf _).symm) hyz)))

theorem transfer_spec [NeZero g] (hg : ∃ t, g = 1 + t * m.factorial)
    (i j k : Fin m) (h : i ≠ j) (h' : i ≠ k) (s : ZMod g × ZMod g) :
    transfer hg i j k h h' (job i s) (job j s) = job k s := by
  change job k ((grid hg i j h).symm ((grid hg i j h) s)) = _
  rw [Equiv.symm_apply_apply]

theorem meetings_count [NeZero g] (i : Fin m) (x : ZMod g) :
    (univ.filter fun s => job i s = x).card = g := by
  have he : (univ.filter fun s => job i s = x) =
      univ.image (fun w : ZMod g => (x - i.val*w,w)) := by
    ext ⟨u,w⟩
    simp only [mem_filter,mem_univ,true_and,mem_image,Prod.mk.injEq,job]
    exact ⟨fun h => ⟨w, by rw [← h,add_sub_cancel_right],rfl⟩, by
      rintro ⟨a,rfl,rfl⟩; exact sub_add_cancel _ _⟩
  rw [he,card_image_of_injective,card_univ,ZMod.card]
  exact fun _ _ h => congrArg Prod.snd h

end
end JS.Assign
