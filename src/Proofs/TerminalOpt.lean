import JointAdjLink
import CurrentCostCertified
import CurrentCostOpenClosed

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop FlowShop.Compression FlowShop.Whole Closing
open Finset
noncomputable section
set_option maxHeartbeats 600000

/-- The upper and lower bounds count the same distinct durations and
the same exceptional operations, including for jobs with a tie. -/
theorem levels (s : Shop) : (heights s).card = height s.p s.m s.n := by
  unfold heights height
  apply congrArg Finset.card
  ext v
  simp only [mem_biUnion,mem_image,Finset.mem_product]
  constructor
  · rintro ⟨j,hj,i,hi,h⟩
    exact ⟨(i,j),⟨hi,hj⟩,h⟩
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,h⟩
    exact ⟨j,hj,i,hi,h⟩

theorem exceptions (s : Shop) : r s = SharpFlow.variation s.p s.m s.n := by
  apply Finset.sup_congr rfl
  intro j _
  unfold prior longs
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨k,mem,eq⟩ := Finset.exists_mem_eq_inf'
      (show (range s.m).Nonempty from ⟨0,mem_range.mpr s.pos⟩) (fun k => s.p k j)
    exact ⟨k,mem,lt_of_eq_of_lt eq.symm h⟩
  · rintro ⟨k,mem,h⟩
    exact lt_of_le_of_lt (least_le (mem_range.mp mem) j) h

def Opt (m n : ℕ) (p : Grid) (T : ℝ) :=
  (∃ s, RealTimes.Rectangular p s m n T) ∧
  ∀ s t, RealTimes.Rectangular p s m n t → T ≤ t

theorem attained {m n : ℕ} {p : Grid} {s : ℕ → ℕ → ℝ} {t : ℝ}
    (hm : 0 < m) (hn : 0 < n) (run : RealTimes.Rectangular p s m n t) :
    ∃ u : ℕ, Opt m n p u := by
  classical
  let good : ℕ → Prop := fun k => ∃ a, Compose.Schedule p a m n k
  have existsGood : ∃ k, good k := ⟨_,_,RealTimes.integral run⟩
  obtain ⟨a,h⟩ := Nat.find_spec existsGood
  refine ⟨Nat.find existsGood,⟨_,real_feasible (s:=⟨m,n,hm,p⟩) h⟩,?_⟩
  intro b u hu
  have nonneg : 0 ≤ u :=
    le_trans (add_nonneg (hu.nonneg 0 0 hm hn) (Nat.cast_nonneg _)) (hu.cap 0 0 hm hn)
  exact le_trans (Nat.cast_le.mpr (Nat.find_min' existsGood
    (show good ⌊u⌋₊ from ⟨_,RealTimes.integral hu⟩))) (Nat.floor_le nonneg)

def Violation (A : Algorithm) (j : Scale) (N : ℕ) (c : ℝ) :=
  ∃ m n p, 2 ≤ n ∧ n ≤ m ∧ Restricted p m n ∧
    (N:ℝ) ≤ parameter m n p j ∧
    ∃ T : ℕ, 0 < T ∧ Opt m n p T ∧ c * parameter m n p j < A.time m n p / T

theorem ratio {A : Algorithm} {j : Scale} {N : ℕ} {c : ℝ}
    (pos : 0 < c) (bad : Counterexample A j N c) : Violation A j N c := by
  obtain ⟨m,n,p,lo,hi,valid,large,s,t,sched,_,worse⟩ := bad
  obtain ⟨T,opt⟩ := attained (by omega) (by omega) sched
  obtain ⟨u,run⟩ := opt.1
  have hp := (valid 0 (by omega)).2 0 (by omega) |>.1
  have gt : 0 < (T:ℝ) := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (run.nonneg 0 0 (by omega) (by omega))
      (Nat.cast_pos.mpr hp)) (run.cap 0 0 (by omega) (by omega))
  refine ⟨m,n,p,lo,hi,valid,large,T,Nat.cast_pos.mp gt,opt,(lt_div_iff₀ gt).mpr ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (opt.2 s t sched)
    (mul_nonneg pos.le ((Nat.cast_nonneg N).trans large))) worse

end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
