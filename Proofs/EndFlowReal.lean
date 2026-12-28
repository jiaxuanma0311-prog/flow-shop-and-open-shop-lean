import WholeEnd
import RealTimes

/-! Comparison of the one integer output with every real feasible
    schedule, without excluding empty jobs or one-machine inputs. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


open FlowShop FlowShop.Compose RealTimes

variable {s : Shop} {n k : ℕ}

theorem classes_log (hn : 2 ≤ n) (hk : k ≤ n) :
    ((1+Nat.clog 2 k : ℕ):ℝ) ≤ 3 * Real.log n / Real.log 2 := by
  have t := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have u : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  apply (le_div_iff₀ t).mpr
  cases e : Nat.clog 2 k with
  | zero =>
    simp only [add_zero,Nat.cast_one,one_mul]
    linarith
  | succ a =>
    have b : 2^a < k := by
      by_contra! h
      have h' := (dyadic _ _).mpr h
      rw [clog_eq,e] at h'
      omega
    have p : (2:ℝ)^a ≤ (n:ℝ) := by exact_mod_cast b.le.trans hk
    have q := Real.log_le_log (by positivity) p
    rw [Real.log_pow] at q
    norm_num only [Nat.cast_add,Nat.cast_one]
    linarith

theorem real_feasible {a b} (h : Schedule s.p a s.m s.n b) :
    Rectangular s.p (fun i j => a i j) s.m s.n b := by
  refine ⟨fun _ _ _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i j hi hj
    exact_mod_cast h.cap i j hi hj
  · intro i k j lt hk hj
    exact_mod_cast h.route i k j lt hk hj
  · intro i j l hi lt hl hp hq
    exact_mod_cast h.mutex i j l hi lt hl hp hq

theorem real_lower {x U} (h : Rectangular s.p x s.m s.n U) (hu : 0 ≤ U) :
    (B s:ℝ) ≤ U :=
  (Nat.cast_le.mpr (lower (integral h))).trans (Nat.floor_le hu)

def constFactor : ℝ := ((120*coeffBound:ℕ):ℝ)

structure ThreeBounds (s : Shop) (b : ℕ) (U : ℝ) : Prop where
  byTime : (b:ℝ) ≤ (heights s).card * constFactor * U
  byLong : (b:ℝ) ≤ (3 * Real.log ((r s:ℝ)+2) / Real.log 2) * constFactor * U
  byMachines : (b:ℝ) ≤ (3 * Real.log (max 2 (s.m:ℝ)) / Real.log 2) * constFactor * U
  byMachinesTwo : 2 ≤ s.m →
    (b:ℝ) ≤ (3 * Real.log s.m / Real.log 2) * constFactor * U

theorem three {b} (hb : b ≤ factor s * B s)
    {x U} (h : Rectangular s.p x s.m s.n U) (hu : 0 ≤ U) : ThreeBounds s b U := by
  let H := min (heights s).card (1 + Nat.clog 2 (K s))
  have h0 : (b:ℝ) ≤ (H:ℝ)*constFactor*(B s:ℝ) := by
    rw [factor,clog_eq] at hb
    unfold constFactor H
    exact_mod_cast hb
  have c0 : 0 ≤ constFactor := Nat.cast_nonneg _
  have grow (z : ℝ) (big : (H:ℝ) ≤ z) : (b:ℝ) ≤ z*constFactor*U :=
    h0.trans (mul_le_mul (mul_le_mul_of_nonneg_right big c0) (real_lower h hu)
      (Nat.cast_nonneg _) (mul_nonneg ((Nat.cast_nonneg H).trans big) c0))
  have l (n) (hn : 2 ≤ n) (hk : K s ≤ n) :
      (H:ℝ) ≤ 3 * Real.log n / Real.log 2 :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (classes_log hn hk)
  have m := (bounds s).2.1
  refine ⟨grow _ (Nat.cast_le.mpr (min_le_left _ _)),grow _ ?_,grow _ ?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using l (r s+2) (by omega) (by unfold K; omega)
  · simpa only [Nat.cast_max,Nat.cast_ofNat] using
      l (max 2 s.m) (le_max_left _ _) (m.trans (le_max_right _ _))
  · intro hm
    exact grow _ (l s.m hm m)

theorem one_output (s : Shop) (li : Signing) :
    ∃ (f : Signs s) (c : Colors ((build s).clk f 0)) (b : ℕ),
      (∀ L, 0 < L → L ≤ (build s).H → (build s).Good f L) ∧
      b = (∑ q ∈ frames ((build s).clk f 0), cost s q) ∧
      Schedule s.p (restore s.p (put c)) s.m s.n b ∧
      Rectangular s.p (fun i j => restore s.p (put c) i j) s.m s.n b ∧
      b ≤ factor s * B s ∧
      ∀ x U, Rectangular s.p x s.m s.n U → 0 ≤ U → ThreeBounds s b U := by
  obtain ⟨f,h,g⟩ := sparse_batches s li
  have a := schedule h (goodColors h)
  exact ⟨f,goodColors h,_,g,rfl,a,real_feasible a,makespan h,
    fun _ _ => three (makespan h)⟩


end
end FlowShop.Whole

