import GameLinear

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {X A D : Type} [Fintype X] [Fintype A] [Fintype D] [Nonempty D]

omit [Nonempty D] in
theorem choose_favorite {S : Type} [Fintype S] [Nonempty S] (f : S → ℝ) :
    ∃ s, ∀ t, f t ≤ f s := by
  obtain ⟨s,_,h⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨s,fun t => h t (Finset.mem_univ t)⟩

theorem weighted_pure (loc : A → X) (mu : X → D → ℝ)
    (hn : ∀ x d, 0 ≤ mu x d) (hm : ∀ x, ∑ d, mu x d ≤ 1)
    (g : A → D → ℝ) (hg : ∀ a d, 0 ≤ g a d) :
    ∃ select : X → D, ∑ a, ∑ d, mu (loc a) d * g a d ≤ ∑ a, g a (select (loc a)) := by
  let gain (x : X) (d : D) := ∑ a, if loc a = x then g a d else 0
  have arg (x : X) : ∃ d, ∀ d', gain x d' ≤ gain x d := choose_favorite (gain x)
  let sel (x : X) := (arg x).choose
  have each (x : X) : ∑ d, mu x d * gain x d ≤ gain x (sel x) := by
    have pos : 0 ≤ gain x (sel x) := by
      unfold gain
      apply Finset.sum_nonneg
      intro a _
      split
      · exact hg a _
      · exact le_rfl
    refine le_trans ?_ (mul_le_of_le_one_left pos (hm x))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left ((arg x).choose_spec d) (hn x d))
  have lhs : ∑ x, ∑ d, mu x d * gain x d = ∑ a, ∑ d, mu (loc a) d * g a d := by
    unfold gain
    simp_rw [Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun a d => mu (loc a) d * g a d)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_comm]
    simp
  have rhs : ∑ x, gain x (sel x) = ∑ a, g a (sel (loc a)) := by
    unfold gain
    rw [Finset.sum_comm]
    simp
  exact ⟨sel, lhs.symm.le.trans ((Finset.sum_le_sum (fun x _ => each x)).trans rhs.le)⟩

end
end FlowShop.Game
