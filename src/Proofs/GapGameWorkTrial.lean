import GapGameWorkSize

namespace FlowShop.Game.Projection.Bundle.Apply.Work
namespace Trial

def test (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range q).all (fun i => decide (2 ≤ i → ¬ i ∣ q))

theorem prime (q : ℕ) : test q = true ↔ q.Prime := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_iff,Nat.prime_def_lt']
  exact and_congr_right' ⟨fun h i a b => h i b a, fun h i a b => h i b a⟩

def candidate (T : ℕ) :=
  ((List.range (2*T)).find? (fun q => decide (T ≤ q) && test q)).getD 0

theorem found {T : ℕ} (ht : 16 ≤ T) :
    (candidate T).Prime ∧ T ≤ candidate T ∧ candidate T < 2*T := by
  unfold candidate
  cases e : (List.range (2*T)).find? (fun q => decide (T ≤ q) && test q) with
  | none =>
    obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (T-1) (by omega)
    exact False.elim (List.find?_eq_none.mp e q (List.mem_range.mpr (by omega))
      (by simp [show T ≤ q by omega,(prime q).mpr hq]))
  | some q =>
    have key := List.find?_some e
    simp only [Bool.and_eq_true] at key
    obtain ⟨lo,ok⟩ := key
    exact ⟨(prime q).mp ok,of_decide_eq_true lo,List.mem_range.mp (List.mem_of_find?_eq_some e)⟩

def divisions (T : ℕ) := ((List.range (2*T)).map (fun q => (List.range q).length)).sum

theorem divisions_le (T : ℕ) : divisions T ≤ 4*T^2 := by
  let l := (List.range (2*T)).map (fun q => (List.range q).length)
  have h := l.sum_le_card_nsmul (2*T) (by
    intro i h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [List.length_range]; exact (List.mem_range.mp hq).le)
  rw [smul_eq_mul] at h
  have len : l.length = 2*T := by simp [l]
  rw [len] at h
  exact h.trans_eq (by ring)

end Trial
end FlowShop.Game.Projection.Bundle.Apply.Work

