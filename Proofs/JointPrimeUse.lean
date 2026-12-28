import JointPrimeSearch
namespace SharpFlow.Advice.Eliminate.Prime.Search

def select (T : ℕ) := scan T (2*T+1)
theorem select_spec (T : ℕ) (pos : 0 < T) :
    Nat.Prime (select T).1 ∧ T ≤ (select T).1 ∧ (select T).1 ≤ 2*T ∧
    (∀ p, T ≤ p → Nat.Prime p → (select T).1 ≤ p) ∧
    (select T).2 ≤ 40*(T+1)^2 := by
  obtain ⟨p,pp,l,h⟩ := Nat.exists_prime_lt_and_le_two_mul T pos.ne'
  obtain ⟨fail,answer,bound⟩ := scan_exact T (2*T+1)
  have ok : (scan T (2*T+1)).1 ≠ 0 := fun e => fail.mp e ⟨p,l.le,by omega,pp⟩
  obtain ⟨ge,lt,pr,minimal⟩ := answer ok
  unfold select
  refine ⟨pr,ge,by omega,fun q hq pq => ?_,by nlinarith⟩
  by_cases u : q < 2*T+1
  · exact minimal q hq u pq
  omega

theorem field (T : ℕ) (large : 2 ≤ T) :
    Nat.Prime (select T).1 ∧ T ≤ (select T).1 ∧ (select T).1 < 2*T ∧
    (select T).2 ≤ 40*(T+1)^2 := by
  obtain ⟨pr,ge,le,_,b⟩ := select_spec T (by omega)
  refine ⟨pr,ge,lt_of_le_of_ne le ?_,b⟩
  intro e
  have p := Nat.prime_def_lt'.mp pr
  exact p.2 2 le_rfl (by omega) (e.symm ▸ dvd_mul_right 2 T)

def rowIndex (q : ℕ) := (select (bits q)).1 - 2

theorem query (q : ℕ) :
    (select (bits q)).1 = pick q ∧ rowIndex q = row q ∧
    (select (bits q)).2 ≤ 40*(bits q+1)^2 := by
  obtain ⟨pr,ge,_,f,c⟩ := select_spec (bits q) (by unfold bits; omega)
  have e := le_antisymm (f (pick q) (bounds q).2.1 (bounds q).1) (first q _ pr ge)
  exact ⟨e,by rw [rowIndex,row,e],c⟩

theorem logarithmic (q : ℕ) (hq : 2 ≤ q) :
    q ≤ 2^(bits q) ∧ (∀ k : ℕ, q ≤ 2^k → bits q ≤ k) ∧
    (select (bits q)).2 ≤ 40*((q-1).log2+2)^2 := by
  refine ⟨lower q,fun k hk => upper hk ?_,(query q).2.2⟩
  by_contra! h
  rw [show k = 0 by omega,pow_zero] at hk
  omega
end SharpFlow.Advice.Eliminate.Prime.Search
