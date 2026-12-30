import CurrentCostKeys
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000


/-- Count the initial segment of successful tests by a bounded scan.
    The second component counts tested positions (including failed ones). -/
def probe (test : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | t+1 =>
    let p := probe test t
    (p.1 + if test t then 1 else 0,p.2+1)

theorem probes (test : ℕ → Bool) (n : ℕ) : (probe test n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [probe,ih]

theorem probe_count (test : ℕ → Bool) (n a : ℕ)
    (yes : ∀ i, test i = true ↔ i < a) :
    (probe test n).1 = min n a := by
  induction n with
  | zero => simp [probe]
  | succ n ih =>
    simp only [probe,ih,yes]
    split <;> omega

def quotient (v den n : ℕ) := probe (fun i => decide ((i+1)*den ≤ v)) n
theorem quotient_eq {v den n : ℕ} (pos : 0 < den) (size : v / den ≤ n) :
    quotient v den n = (v / den,n) := by
  apply Prod.ext
  · unfold quotient
    rw [probe_count _ _ (v/den),min_eq_right size]
    intro i
    simp only [decide_eq_true_eq,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le pos]
  exact probes _ _

def roundScan (B k p : ℕ) :=
  probe (fun i => decide ((2:ℕ)^i * B < p*k)) (roundsFor k)
theorem roundScan_eq {B k p : ℕ} (src : p ≤ B) :
    roundScan B k p = (roundAt B k p, roundsFor k) := by
  apply Prod.ext
  · unfold roundScan
    rw [probe_count _ _ (roundAt B k p),min_eq_right (roundAt_cap (k:=k) src).le]
    intro i
    by_cases bp : 0 < B
    · simp only [decide_eq_true_eq,← not_le,roundAt_iff bp]
    have z : B = 0 := by omega
    have pz : p = 0 := by omega
    simp [z,pz,roundAt,Batching.up]
  exact probes _ _

theorem roundsScan {k m : ℕ} (km : k ≤ m) :
    probe (fun i => decide ((2:ℕ)^i < k)) m = (Nat.clog 2 k,m) := by
  apply Prod.ext
  · have size : Nat.clog 2 k ≤ m := (Nat.le_pow_iff_clog_le (by decide)).mp
      (km.trans Nat.lt_two_pow_self.le)
    rw [probe_count _ _ (Nat.clog 2 k),min_eq_right size]
    intro i
    simp only [decide_eq_true_eq,← not_le,Nat.le_pow_iff_clog_le (by decide : 1 < 2)]
  exact probes _ _

variable {s : Shop} {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] (d : Cuts s k I)

include d in
omit [DecidableEq I] in
theorem item_count : Fintype.card I ≤ s.n*s.m := by
  have u : (∑ _ : I, 1) ≤ ∑ i, (d.machines i).card :=
    sum_le_sum fun i _ => card_pos.mpr (d.some i)
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using u.trans (incidence d)

omit [DecidableEq I] [Fintype I] in
theorem width_scan (s : Shop) :
    quotient s.m (K s) s.m = (RunCuts.width s,s.m) :=
  quotient_eq (Compression.bounds s).1 (Nat.div_le_self _ _)

omit [DecidableEq I] [Fintype I] in
theorem cursor_scan (s : Shop) {a j : ℕ} (job : j < s.n) (le : a ≤ s.m) :
    let w := RunCuts.width s
    let t := RunCuts.cursor s j a
    quotient t w (3*s.m) = (t / w,3*s.m) := by
  intro w t
  have pos : 0 < w := RunCuts.width_pos s
  apply quotient_eq pos
  have b : t ≤ a + 2*prior s j a*w := RunCuts.budget s j a
  have count : prior s j a ≤ r s :=
    (prior_mono s j le).trans (le_sup (f:=fun u => prior s u s.m) (mem_range.mpr job))
  have cap : prior s j a ≤ s.m := count.trans (Nat.le_trans
    (show r s ≤ K s by unfold K; omega) (Compression.bounds s).2.1)
  have h : t ≤ 3*s.m*w := calc
    _ ≤ a + 2*prior s j a*w := b
    _ ≤ s.m*w + 2*s.m*w := Nat.add_le_add
      (le.trans (Nat.le_mul_of_pos_right _ pos)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap))
    _ = _ := by ring
  exact (Nat.div_le_div_right h).trans (by rw [Nat.mul_div_cancel _ pos])

omit [DecidableEq I] [Fintype I] in
theorem key_scan (s : Shop) {a j : ℕ} (job : j < s.n) (lt : a < s.m) :
    quotient (RunCuts.slot s j a) (RunCuts.width s) (4*s.m) =
      (RunCuts.key s j a,4*s.m) := by
  apply quotient_eq (RunCuts.width_pos s)
  have b : K s ≤ s.m := (Compression.bounds s).2.1
  have h := RunCuts.key_bound s j job lt
  change RunCuts.key s j a ≤ _
  unfold K at b h
  omega

variable (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)

omit [DecidableEq I] in
theorem initial_checked (i : I) :
    (Greedy.plan d hk area).initial i =
    ((2*(∑ t, if (d.item t).job = (d.item i).job ∧ (d.item t).lo ≤ (d.item i).lo
      then 2^itemExponent d t else 0) +
    ∑ j ∈ range (roundsFor k), 2^j *
      (trace (Greedy.value d j (d.item i).job) ((d.item i).lo+1)).1.1 : ℕ):ℤ) := by
  change (coord d (Greedy.assign d) i : ℤ) = _
  simp only [coord,baseLength,sameJob,sum_filter,ite_and,priorGaps,assigned_by_trace]

omit [DecidableEq I] in
theorem tag_checked {j : ℕ} (hj : j < roundsFor k) (i : I) :
    ((data d hk area).block j i).2.val =
      (trace (Greedy.value d j (d.item i).job) ((d.item i).lo+1)).1.1 := by
  have gh : 2^j * Greedy.assign d j i ≤ priorGaps (Greedy.assign d) k i :=
    single_le_sum (f:=fun j => 2^j*Greedy.assign d j i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
  have a : Greedy.assign d j i ≤ 2^j * Greedy.assign d j i :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have u := (Greedy.plan d hk area).cap i
  change ((coord d (Greedy.assign d) i : ℤ).toNat) ≤ 168*k at u
  rw [Int.toNat_natCast] at u
  unfold coord at u
  change Greedy.assign d j i % (168*k+1) = _
  rw [Nat.mod_eq_of_lt (by omega),assigned_by_trace]

variable {ω M : ℝ} (o : Solver ω M) {x : ℕ → I → ℤ}
theorem bucket_checked (run : follows o d hk area x) (i : I)
    {j : ℕ} (hj : j ≤ roundsFor k) (den : ℕ) (hd : 0 < den) :
    let b := quotient (x j i).toNat den (172*k)
    (b.1:ℤ) = x j i / (den:ℤ) ∧ b.2 = 172*k := by
  intro b
  have z := (Greedy.plan d hk area).zero i
  have c := (Greedy.plan d hk area).cap i
  rw [← run.1] at z c
  have mv := run_moving run.2 i z
  have cap : (x j i).toNat < 172*k := by
    have g := drift mv j hj
    have g' := drift mv (roundsFor k) le_rfl
    have w : 2^roundsFor k ≤ 4*k := roundAt_size hk
    omega
  have h := quotient_eq hd ((Nat.div_le_self (x j i).toNat den).trans cap.le)
  have p := run_nonnegative run.2 i z j hj
  simp only [b,h,Int.natCast_ediv,Int.toNat_of_nonneg p,and_self]

end
end CurrentUpper.Charged

