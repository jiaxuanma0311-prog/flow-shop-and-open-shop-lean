import UniformWorkSlice
import JointPrimeUse
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}


private def dividesIn (n j : Nat) :=
  decide (2 ≤ j) && decide (j < n) && decide (n % j = 0)

private def tryPrime (K lo n : Nat) :=
  (decide (lo ≤ n) && decide (2 ≤ n)) &&
    decide (seq (((List.range K).filter (dividesIn n)).map W.nat) = W.nil)

private theorem test_iff {n K lo : Nat} (h : n < K) :
    tryPrime K lo n = true ↔ lo ≤ n ∧ Nat.Prime n := by
  have nil (xs : List Nat) : seq (xs.map W.nat) = W.nil ↔ xs = [] := by
    cases xs <;> simp [seq]
  simp only [tryPrime,Bool.and_eq_true,decide_eq_true_eq,nil,List.filter_eq_nil_iff,
    List.mem_range,dividesIn,Nat.prime_def_lt',Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨⟨l,t⟩,e⟩
    exact ⟨l,t,fun j hj hj' eq => e j (by omega) ⟨⟨hj,hj'⟩,eq⟩⟩
  · exact fun ⟨l,t,e⟩ => ⟨⟨l,t⟩,fun j _ h => e j h.1.1 h.1.2 h.2⟩

private def span (q : Nat) := 2*q + 3
private def primes (q : Nat) :=
  (List.range (span q)).filter (tryPrime (span q) (Prime.bits q))

private theorem choices (q : Nat) :
    (seq ((primes q).map W.nat)).fst = W.nat (Prime.pick q) := by
  have mem (n : Nat) : n ∈ primes q ↔ n < span q ∧ Prime.bits q ≤ n ∧ Nat.Prime n := by
    rw [primes,List.mem_filter,List.mem_range]
    exact and_congr_right fun h => test_iff h
  obtain ⟨pr,ge,le⟩ := Prime.bounds q
  have present := (mem (Prime.pick q)).mpr ⟨by
    have := Nat.log2_le_self (q-1)
    unfold span
    unfold Prime.slots Prime.bits at le
    omega,ge,pr⟩
  have sorted : List.Pairwise (· < ·) (primes q) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  cases e : primes q with
  | nil => rw [e] at present; contradiction
  | cons x xs =>
    have first := (mem x).mp (by rw [e]; simp)
    have upper := Prime.first q x first.2.2 first.2.1
    rw [e,List.mem_cons] at present
    rw [e,List.pairwise_cons] at sorted
    have eq : x = Prime.pick q := by
      rcases present with h|h
      · exact h.symm
      · have := sorted.1 _ h; omega
    rw [eq]
    rfl

theorem row_le (q : Nat) : Prime.Search.rowIndex q ≤ span q := by
  have h := (Prime.bounds q).2.2
  have l := Nat.log2_le_self (q-1)
  unfold Prime.slots Prime.bits at h
  rw [(Prime.Search.query q).2.1,Prime.row]
  unfold span
  omega

private theorem prime_select {u : W → W} (hu : m.poly u)
    (hl : m.poly (fun s => W.nat (Prime.bits (u s).list.length))) :
    m.poly (fun s => W.nat (Prime.pick (u s).list.length)) := by
  have all := m.tabs hu 2 3
  have n := m.right m.identity
  have j := m.right m.identity
  have t := m.const (.nat 2)
  have old := m.right (m.left m.identity)
  have bad := m.both (m.both (m.le t j) (m.lt j old))
      (m.eq (m.mod old j) (m.const (.nat 0)))
  have no := m.eq (m.keep (m.compose (m.left m.identity) all) bad) (m.const .nil)
  have test := m.both (m.both (m.le (m.compose (m.left m.identity) hl) n) (m.le t n)) no
  have first := m.left (m.keep all test)
  apply native_congr first
  intro s
  simp only [list_seq,List.filter_map,Function.comp_def,W.nat.injEq]
  exact choices (u s).list.length

theorem row_unary {u : W → W} (hu : m.poly u)
    (hl : m.poly (fun s => W.nat (Prime.bits (u s).list.length))) :
    ∃ v : W → W, m.poly v ∧ ∀ s, (v s).list.length = Prime.Search.rowIndex (u s).list.length := by
  have r := m.sub (prime_select hu hl) (m.const (.nat 2))
  refine ⟨_,slice_take (m.tabs hu 2 3) r,?_⟩
  intro s
  simp only [list_seq,List.length_take,List.length_map,List.length_range,W.num]
  have l := row_le (u s).list.length
  rw [(Prime.Search.query _).2.1,Prime.row] at l ⊢
  exact min_eq_left l

end SharpFlow.Advice.Eliminate.UniformWork
