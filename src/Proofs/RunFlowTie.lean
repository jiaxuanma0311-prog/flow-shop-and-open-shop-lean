import EndFlowRound

/-! Unique sort keys retain the clock order and break ties by the
    job and its position. The counted insertion sort therefore computes
    exactly the enumeration used by the grouping recurrence. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


def code (o : Op s) := o.1.val*s.m + o.2.val

theorem pieces (j : Fin s.n) : (build s).n j ≤ s.m :=
  card_image_le.trans ((card_le_card (filter_subset _ _)).trans (card_range _).le)

theorem code_lt (o : Op s) : code o < s.n*s.m := by
  have b := Nat.mul_le_mul_right s.m o.1.isLt
  rw [Nat.succ_mul] at b
  exact lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le o.2.isLt (pieces _)) _) b

theorem code_inj : Function.Injective (code (s:=s)) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ h
  change j.val*s.m+x.val = k.val*s.m+y.val at h
  have a := x.isLt.trans_le (pieces j)
  have b := y.isLt.trans_le (pieces k)
  have e : j = k := by
    apply Fin.ext
    rcases lt_trichotomy j.val k.val with l|l|l
    · have w := Nat.mul_le_mul_right s.m l
      rw [Nat.succ_mul] at w
      omega
    · exact l
    · have w := Nat.mul_le_mul_right s.m l
      rw [Nat.succ_mul] at w
      omega
  subst k
  rw [show x=y from Fin.ext (by omega)]

def key (t : Op s → ℕ) (o : Op s) := t o*(s.n*s.m)+code o

theorem key_lt {t : Op s → ℕ} {o u : Op s} (lt : t o < t u) : key t o < key t u := by
  have a := Nat.mul_le_mul_right (s.n*s.m) lt
  rw [Nat.succ_mul] at a
  unfold key
  have := code_lt o
  omega

theorem key_inj (t : Op s → ℕ) : Function.Injective (key t) := by
  intro o u h
  rcases lt_trichotomy (t o) (t u) with l|l|l
  · exact False.elim ((key_lt l).ne h)
  · unfold key at h
    rw [l] at h
    exact code_inj (Nat.add_left_cancel h)
  · exact False.elim ((key_lt l).ne h.symm)

theorem unique {I : Type} {k : I → ℕ} (inj : Function.Injective k)
    {xs ys : List I} (a : Increasing k xs) (b : Increasing k ys) (perm : xs.Perm ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_of_length_eq_zero perm.length_eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => have := perm.length_eq; simp at this
    | cons y ys =>
      have u := List.pairwise_cons.mp a
      have v := List.pairwise_cons.mp b
      have le : k x ≤ k y := by
        rcases List.mem_cons.mp (perm.mem_iff.mpr (List.mem_cons_self)) with eq|m
        · exact le_of_eq (congrArg k eq.symm)
        · exact u.1 y m
      have ge : k y ≤ k x := by
        rcases List.mem_cons.mp (perm.mem_iff.mp (List.mem_cons_self)) with eq|m
        · exact le_of_eq (congrArg k eq.symm)
        · exact v.1 x m
      have e := inj (le_antisymm le ge)
      subst y
      exact congrArg (List.cons x) (ih u.2 v.2 ((List.perm_cons _).mp perm))

def sorted (t : Op s → ℕ) := keySort (key t) (univ : Finset (Op s)).toList

theorem exact_sort (t : Op s → ℕ) :
    (sorted t).1 = List.ofFn (Greedy.enumeration (key t)) ∧
    (sorted t).2 ≤ (s.n*s.m)^2 := by
  obtain ⟨perm,inc,le⟩ := sorted_cost (key t) (univ : Finset (Op s)).toList
  rw [length_toList,card_univ] at le
  refine ⟨unique (key_inj t) inc ?_ (perm.trans ?_),le.trans (Nat.pow_le_pow_left (op_count s) _)⟩
  · exact List.pairwise_ofFn.mpr (fun _ _ h => (Greedy.sorted_exists _).choose_spec h.le)
  · let e := Greedy.enumeration (key t)
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_ofFn.mpr e.injective)).mpr
    intro o
    exact ⟨fun _ => List.mem_ofFn.mpr (e.surjective o),fun _ => mem_toList.mpr (mem_univ _)⟩


end
end FlowShop.RunFlow

