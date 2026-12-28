import CurrentCostSchedule
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Events
variable {s : Shop} {k : ℕ} {I C : Type} [Fintype I] [DecidableEq I]
  (d : Cuts s k I) (u : Blocks I C) (x : ℕ → I → ℤ)

/-- A padded straight-line pass. The first four entries are the respective
    numbers of indexed reads, arithmetic instructions, comparisons and
    writes per visit. The last two units pay for the counter and loop test.
    Bounds include initialization and null records. Arithmetic on integers
    and exact ratios is charged, not the number of bits in a register. -/
def pass (reads ops comparisons writes visits : ℕ) :=
  (reads + ops + comparisons + writes + 2) * visits

/-- N=mn, l=number of intervals, q=number of rounds. The same padded
    passes cover the singleton extraction (only the first of the 4k keys
    per possible input position is needed there) and the run extraction.
    The entry arrays are filled before keys and machine ranges are used.
    Items are indexed by their order in this scan.
    1. Load sums, minima, long counts and maxima over jobs and machines.
    2. Width and ceil-log scans, powers 2^j, (3/5)^j and charge weights.
    3. Prefix cursor, slot and run key, with bounded quotient scans.
    4. Membership, first/last, processing time over all 4k candidate keys.
    5. Round and coefficient by the first passing power comparison.
    6. Fill each Greedy.value cell by testing all l item starts, saving
       prefix counters and scan labels. Arithmetic of trace is separate.
    7. Base lengths and the dot product of labels with dyadic powers. -/
def prepare (N n m l k q : ℕ) :=
  pass 12 10 8 10 (N+n+m+1) +
  pass 6 9 4 6 (m+m+q+1) +
  pass 8 10 4 6 (N*(3*m+4*m+1)) +
  pass 8 4 6 6 (n*(4*k)*(m+1)) +
  pass 6 6 3 5 (l*(q+1)) +
  pass 8 4 5 5 (q*N*(l+1)) +
  pass 8 6 4 4 (l*(l+q+1))

theorem prepare_le {N n m l k q : ℕ} (p : 0 < N)
    (hn : n ≤ N) (hm : m ≤ N) (hl : l ≤ N) (hk : k ≤ N) (hq : q ≤ 2*N) :
    prepare N n m l k q ≤ 2000*N^3 := by
  apply le_trans (b:=prepare N N N N N (2*N))
  · unfold prepare pass
    gcongr
  have a : N ≤ N^2 := by rw [sq]; exact Nat.le_mul_of_pos_right N p
  have b : N^2 ≤ N^3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ p
  unfold prepare pass
  nlinarith only [a,b,p]

/-- The row work uses the uncompressed source count S. Identical supports
    may occur many times. Pack them before comparing integer keys. We count:
    the full machine scans for emitting sources, the table of all
    nonnegative position quotients at the current scale, the support
    tests and binary packing, all ordered row-key and column-key pairs,
    dense zero initialization, a scatter pass over every representative
    and every item, and the sign updates and retained batch labels.
    No comparison of arbitrary finite sets is a primitive. -/
def matrixPass (l m k levels S R V : ℕ) :=
  pass 6 5 4 6 (l*(m+1)+S) +
  pass 4 5 3 3 (l*levels*(172*k+1)) +
  pass 10 5 5 4 (S*l) +
  pass 5 3 4 4 (S*S+l*l) +
  pass 1 2 1 1 (R*V) +
  pass 9 6 4 5 (R*l) +
  pass 6 6 4 4 (l*(172*k+1)+1)

def iteration {s : Shop} {k : ℕ} (j : ℕ) (v : I → ℤ) [DecidableEq C] :=
  let a := actual u j v
  matrixPass (Fintype.card I) s.m k (j+1) (sources u j).card (rows a).card (cols a).card

theorem pass_le {N q m k l r S R V : ℕ}
    (p : 0 < N) (z : 0 < q) (hm : m ≤ N) (hk : k ≤ N) (hl : l ≤ N)
    (hr : r ≤ q) (hs : S ≤ N*q) (row : R ≤ S) (col : V ≤ l) :
    matrixPass l m k r S R V ≤ 10000*(N*q)^2 := by
  have pn := Nat.le_mul_of_pos_right N z
  have pos : 1 ≤ N*q := Nat.mul_pos p z
  have a : m+1 ≤ 2*(N*q) := by omega
  have b : 172*k+1 ≤ 173*(N*q) := by omega
  have c : l*r ≤ N*q := Nat.mul_le_mul hl hr
  have f : N*q ≤ (N*q)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ pos
  have d := hl.trans pn
  have e := row.trans hs
  have g := col.trans d
  unfold matrixPass pass
  have trips₁ := Nat.mul_le_mul d a
  have trips₂ := Nat.mul_le_mul c b
  have trips₃ := Nat.mul_le_mul hs d
  have trips₄ := Nat.mul_le_mul hs hs
  have trips₅ := Nat.mul_le_mul d d
  have trips₆ := Nat.mul_le_mul e g
  have trips₇ := Nat.mul_le_mul e d
  have trips₈ := Nat.mul_le_mul d b
  nlinarith only [trips₁,trips₂,trips₃,trips₄,trips₅,trips₆,trips₇,trips₈,f,pos,hs]

variable (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
def rounds := ∑ j : Fin (roundsFor k),
  iteration (s:=s) (k:=k) (data d hk area) j.val (x (j.val+1))

theorem rounds_le (km : k ≤ s.m) (hn : 0 < s.n) :
    rounds d x hk area ≤ 320000*(s.n*s.m)^3 := by
  let N := s.n*s.m
  let q := roundsFor k
  have p : 0 < N := Nat.mul_pos hn s.pos
  have z : 0 < q := by unfold q roundsFor; omega
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have small : q^3 ≤ 32*N := by
    have a := cube q
    have w : 2^q ≤ 4*k := roundAt_size hk
    omega
  have per (j : Fin q) :
      iteration (s:=s) (k:=k) (data d hk area) j.val (x (j.val+1)) ≤ 10000*(N*q)^2 := by
    apply pass_le p z hm (km.trans hm) (item_count d) j.isLt
    · exact (sources_le _ _).trans (Nat.mul_le_mul (incidence d) j.isLt)
    · rw [←rows_exact]
      exact card_image_le
    · exact card_image_le.trans (le_of_eq card_univ)
  apply (sum_le_sum (fun j _ => per j)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  calc
    _ = 10000*N^2*q^3 := by ring
    _ ≤ 10000*N^2*(32*N) := Nat.mul_le_mul_left _ small
    _ = _ := by unfold N; ring

end Events
end
end CurrentUpper.Charged

