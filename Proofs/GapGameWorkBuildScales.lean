import GapGameWorkBuildUpdate
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option maxHeartbeats 1400000

/-- At step n+1 the previously reached index is tested. Once it
    succeeds no larger powers are evaluated. -/
def search (test : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => let j := search test n; if test j then j else n+1

theorem search_spec (test : ℕ → Bool) (n : ℕ) :
    search test n ≤ n ∧ ∀ i, i ≤ n → test i = true →
      test (search test n) = true ∧ search test n ≤ i := by
  induction n with
  | zero =>
    simp only [search]
    refine ⟨le_rfl,?_⟩
    intro i h hi
    have : i = 0 := by omega
    subst i
    exact ⟨hi,le_rfl⟩
  | succ n ih =>
    simp only [search]
    by_cases h : test (search test n) = true
    · rw [if_pos h]
      refine ⟨ih.1.trans (Nat.le_succ n),fun i hi t => ⟨h,?_⟩⟩
      by_cases hi' : i ≤ n
      · exact (ih.2 i hi' t).2
      exact ih.1.trans (by omega)
    · rw [if_neg h]
      refine ⟨le_rfl,fun i hi t => ?_⟩
      have : i = n+1 := by
        by_contra e
        exact h (ih.2 i (by omega) t).1
      subst i
      exact ⟨t,le_rfl⟩

def width (P z : ℕ) := search (fun i => decide (P ≤ i^z)) P
def depth (u N : ℕ) := search (fun i => decide (N ≤ u^(8^i))) N

variable {u a P z N : ℕ}
theorem width_ok (ha : 10 ≤ a) (hz : 1024*a ≤ z) (large : 8^z ≤ P) :
    P ≤ (width P z)^z ∧ 16 ≤ 2*width P z ∧ ((2*width P z)^(32*a))^16 ≤ P := by
  obtain ⟨w,lo,short,hu,size⟩ := choose_scale ha hz large
  have h := (search_spec (fun i => decide (P ≤ i^z)) P).2
  have low : P ≤ (width P z)^z :=
    of_decide_eq_true (h P le_rfl (decide_eq_true (Nat.le_self_pow (by omega) _))).1
  have le : w ≤ P := by
    by_contra e
    exact (short P (by omega)).not_le (Nat.le_self_pow (by omega) _)
  have eq : width P z = w := le_antisymm (h w le (decide_eq_true lo)).2
    (le_of_not_gt (fun lt => (short _ lt).not_le low))
  rw [eq]
  exact ⟨lo,hu,size⟩

theorem depth_ok (hu : 2 ≤ u) (bound : u ≤ N) :
    N ≤ u^(8^(depth u N)) ∧ u^(8^(depth u N)) ≤ N^8 ∧ depth u N ≤ N := by
  have h := search_spec (fun i => decide (N ≤ u^(8^i))) N
  have top : N ≤ u^(8^N) :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hu N).trans
      (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 8) N))))
  refine ⟨of_decide_eq_true (h.2 N le_rfl (decide_eq_true top)).1,?_,h.1⟩
  cases e : depth u N with
  | zero => simpa using bound.trans (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) N)
  | succ j =>
    have d : depth u N ≤ N := h.1
    have low : u^(8^j) ≤ N := by
      by_contra bad
      have : depth u N ≤ j := (h.2 j (by omega)
        (decide_eq_true (le_of_not_ge bad))).2
      omega
    rw [pow_succ,pow_mul]
    exact Nat.pow_le_pow_left low 8

#print axioms depth_ok
#print axioms width_ok
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
