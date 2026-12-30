import UpperGreedy
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {s : Shop} {k : ℕ} {I : Type} [Fintype I] (d : Cuts s k I)

/-- One pass over the m possible starts of a job. Each transition
    charges one addition, one comparison, and at most one increment.
    The trace records the state after every step, including zero weights. -/
def trace (w : ℕ → ℝ) : ℕ → (ℕ × ℝ) × ℕ
  | 0 => ((0,0),0)
  | n+1 =>
    let o := trace w n
    let q := o.1.2 + w n
    if q ≤ 1 then ((o.1.1,q),o.2+2) else ((o.1.1+1,w n),o.2+3)

theorem scan_exact (w : ℕ → ℝ) (n : ℕ) :
    trace w n = (Greedy.scan w n, 2*n + (Greedy.scan w n).1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace,ih,Greedy.scan]
    dsimp only
    split <;> simp only [Prod.mk.injEq,true_and] <;> omega

def breaks (j a : ℕ) := (trace (Greedy.value d j a) s.m).1.1

theorem breaks_le (a : ℕ) (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k) :
    ∑ j ∈ range (roundsFor k), breaks d j a ≤ 156*k := by
  let items := univ.filter (fun t => (d.item t).job = a)
  have cap : (∑ t ∈ items, (2:ℝ)^itemExponent d t) ≤ 6*k := by
    rcases items.eq_empty_or_nonempty with z | ⟨i,hi⟩
    · rw [z,sum_empty]; positivity
    simpa only [sameJob,(mem_filter.mp hi).2] using area i
  have per (j : ℕ) : (breaks d j a:ℝ) ≤
      2*((2:ℝ)^j * ∑ t ∈ items, atScale (itemExponent d t) j) := by
    obtain ⟨v,_,l⟩ := Greedy.state _ (Greedy.value_bounds d j a) s.m
    rw [Greedy.value_sum d j a] at l
    rw [breaks,scan_exact]
    apply (le_trans (le_add_of_nonneg_right v) l).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change (∑ t ∈ items, atScale (itemExponent d t) j) ≤ _
    have p : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    apply le_mul_of_one_le_left _ p
    exact sum_nonneg fun t _ => (Midpoint.bounds d j t).1
  have mass : (∑ j ∈ range (roundsFor k), (2:ℝ)^j *
      (∑ t ∈ items, atScale (itemExponent d t) j)) ≤ 13*(6*k) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 13))
    rw [mul_sum]
    exact sum_le_sum fun t _ => weighted_cap _ _
  have z := sum_le_sum (s:=range (roundsFor k)) fun j _ => per j
  rw [←mul_sum,←Nat.cast_sum] at z
  have h : ((∑ j ∈ range (roundsFor k), breaks d j a:ℕ):ℝ) ≤ 156*k := by linarith
  exact_mod_cast h

def scanCharge := ∑ j ∈ range (roundsFor k), ∑ a ∈ range s.n,
  (trace (Greedy.value d j a) s.m).2

theorem round_bound (km : k ≤ s.m) : roundsFor k ≤ s.m+1 := by
  have h : Nat.clog 2 k ≤ s.m := (Nat.le_pow_iff_clog_le (by decide)).mp
    (km.trans (Nat.lt_two_pow_self.le))
  unfold roundsFor
  omega

theorem scan_cost (km : k ≤ s.m) (area : ∀ i,
    (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k) :
    scanCharge d ≤ 160*(s.n*s.m)*s.m := by
  rw [scanCharge,sum_comm]
  have pos := s.pos
  let f := fun j a => (trace (Greedy.value d j a) s.m).2
  have per (a) : ∑ j ∈ range (roundsFor k), f j a ≤ 160*s.m*s.m := by
    have eq (j) : f j a = 2*s.m + breaks d j a := by simp only [f,breaks,scan_exact]
    simp_rw [eq,sum_add_distrib,sum_const,card_range,smul_eq_mul]
    calc
      _ ≤ 2*s.m*(2*s.m)+156*(s.m*s.m) := Nat.add_le_add
        (Nat.mul_le_mul_right _ (by have := round_bound km; omega))
        ((breaks_le d a area).trans (Nat.mul_le_mul_left _ (km.trans
          (Nat.le_mul_of_pos_left _ pos))))
      _ = _ := by ring
  refine (sum_le_sum (s:=range s.n) (fun a _ => per a)).trans ?_
  rw [sum_const,card_range,smul_eq_mul]; exact le_of_eq (by ring)

end
end CurrentUpper.Charged

