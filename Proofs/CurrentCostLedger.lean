import CurrentCostEvents
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Events
open Output
variable {s : Shop} {k : ℕ} {I C : Type} [Fintype I] [DecidableEq I]
  (d : Cuts s k I) (u : Blocks I C) (x : ℕ → I → ℤ)

/-- Prefix maxima for restoring zero visits. One step per matrix entry. -/
def restorePass (p a : ℕ → ℕ → ℕ) (j : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let y := restorePass p a j i
    (if 0 < p i j then max y.1 (a i j+p i j) else y.1,y.2+1)

theorem restore_ok (p a : ℕ → ℕ → ℕ) (j i : ℕ) :
    restorePass p a j i = (Compose.past p a j i,i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [restorePass,Compose.past,ih]

/-- The first pass selects the items of the batch and inserts their
    constant-sized records. The second charges the measured comparison
    count. A DP cell includes one lookup in the preceding row, one in the
    previous column, additions, a maximum and the output writes. The
    last pass computes the actual duration and all preceding offsets. -/
def batchPass (z : Slot) :=
  pass 10 6 6 8 (Fintype.card I + 1) +
  pass 6 3 5 5 (sort (batch d u x z)).2 +
  pass 12 6 6 8 (table s.m (seq d u x z)).cells +
  pass 8 7 6 5 (s.m+(active u x).card+s.n*s.m+1)

/-- Deduplicate the assigned slots by all pairs. Look up the unique
    owning interval for each input cell and run the zero restoration. -/
def output :=
  pass 8 4 4 4 (Fintype.card I * Fintype.card I + 1) +
  (∑ z ∈ active u x, batchPass d u x z) +
  pass 10 6 6 6 (s.n*s.m*(Fintype.card I+1)) +
  pass 5 4 4 3 (∑ j ∈ range s.n, (restorePass s.p (positive d u x) j s.m).2)

omit [DecidableEq I] in
theorem active_le : (active u x).card ≤ Fintype.card I :=
  card_image_le.trans (le_of_eq card_univ)

omit [DecidableEq I] in
theorem batch_le (hn : 0 < s.n) (z : Slot) :
    batchPass d u x z ≤ 400*(s.n*s.m)^2 := by
  let N := s.n*s.m
  have p : 0 < N := Nat.mul_pos hn s.pos
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have hi : Fintype.card I ≤ N := item_count d
  have hb := (active_le u x).trans hi
  have len : (batch d u x z).length ≤ N := by
    unfold batch listed
    rw [List.length_map,length_toList]
    exact card_le_univ _ |>.trans hi
  have sr : (sort (batch d u x z)).2 ≤ N^2 :=
    (sort_ok _).2.trans (Nat.pow_le_pow_left len 2)
  have cells : (table s.m (seq d u x z)).cells ≤ N^2 := by
    rw [(table_ok _ _).1,seq,(sort_perm _).length_eq,sq]
    exact Nat.mul_le_mul len hm
  have a : N ≤ N^2 := by rw [sq]; exact Nat.le_mul_of_pos_right N p
  unfold batchPass pass
  change _ + 28*(s.m + (active u x).card + N + 1) ≤ 400*N^2
  omega

omit [DecidableEq I] in
theorem output_le (hn : 0 < s.n) :
    output d u x ≤ 600*(s.n*s.m)^3 := by
  let N := s.n*s.m
  have p : 0 < N := Nat.mul_pos hn s.pos
  have hi : Fintype.card I ≤ N := item_count d
  have batches : (∑ z ∈ active u x, batchPass d u x z) ≤ 400*N^3 := by
    apply (sum_le_sum (s:=active u x) (fun z _ => batch_le d u x hn z)).trans
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ ((active_le u x).trans hi)).trans (le_of_eq (by unfold N; ring))
  have a : N ≤ N^2 := by rw [sq]; exact Nat.le_mul_of_pos_right N p
  have b : N^2 ≤ N^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ p
  have self : Fintype.card I * Fintype.card I ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul hi hi
  have own : N*(Fintype.card I+1) ≤ N^2 + N := by
    rw [sq,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _
  have r : (∑ j ∈ range s.n, (restorePass s.p (positive d u x) j s.m).2) = N := by
    simp only [restore_ok,sum_const,card_range,smul_eq_mul,N]
  rw [output,r]
  unfold pass
  change _ + 30*(N*(Fintype.card I+1)) + 18*N ≤ 600*N^3
  omega

variable (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
/-- No unspecified residual term. Greedy scan arithmetic and the calls
    to the signing primitive are charged separately by 'bill'. -/
def extra :=
  prepare (s.n*s.m) s.n s.m (Fintype.card I) k (roundsFor k) +
  rounds d x hk area + output d (data d hk area) x

theorem extra_le (km : k ≤ s.m) (hn : 0 < s.n) :
    extra d x hk area ≤ 322600*(s.n*s.m)^3 := by
  have hm : s.m ≤ s.n*s.m := Nat.le_mul_of_pos_left _ hn
  have pos : 0 < s.n*s.m := Nat.mul_pos hn s.pos
  have hq : roundsFor k ≤ 2*(s.n*s.m) := by have := round_bound km; omega
  have pay := prepare_le pos (Nat.le_mul_of_pos_right s.n s.pos) hm
    (item_count d) (km.trans hm) hq
  have step := rounds_le d x hk area km hn
  have out := output_le d (data d hk area) x hn
  unfold extra
  omega

end Events
end
end CurrentUpper.Charged

