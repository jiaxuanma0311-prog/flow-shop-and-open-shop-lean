import CurrentCostBill
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

theorem singles_area (s : Shop) (i : PositiveEntry s) :
      (∑ t ∈ sameJob (singles s) i, (2:ℝ)^itemExponent (singles s) t) ≤ 6*s.m := by
    have h : (∑ t ∈ sameJob (singles s) i, (2:ℕ)^itemExponent (singles s) t) ≤ 3*s.m :=
      single_area s i.val.2
    have hn := h.trans (Nat.mul_le_mul_right s.m (by decide : 3 ≤ 6))
    exact_mod_cast hn

theorem pieces_area (s : Shop) (i : RunCuts.Piece s) :
      (∑ t ∈ sameJob (RunCuts.cuts s) i, (2:ℝ)^itemExponent (RunCuts.cuts s) t) ≤ 6*K s := by
    have h : (∑ t ∈ sameJob (RunCuts.cuts s) i, (2:ℕ)^itemExponent (RunCuts.cuts s) t) ≤ 6*K s :=
      RunCuts.nominal_area s ((RunCuts.cuts s).item i).job
    exact_mod_cast h

variable {ω M A : ℝ} (o : Solver ω M) (s : Shop)
  (hn : 0 < s.n) (hm : 2 ≤ s.m)
  (lo : 2 < ω) (hi : ω < 593/250) (hM : 0 ≤ M) (ha : 0 ≤ A)

theorem assigned_by_trace {I : Type} [Fintype I] {k : ℕ} (d : Cuts s k I) (j : ℕ) (i : I) :
    Greedy.assign d j i =
      (trace (Greedy.value d j (d.item i).job) ((d.item i).lo+1)).1.1 := by
  rw [scan_exact]
  rfl

include hn hm lo hi hM ha in
theorem machines
    (other : (ℕ → PositiveEntry s → ℤ) → ℕ)
    (aux : ∀ x, follows o (singles s) s.pos (singles_area s) x →
      (other x:ℝ) ≤ A * ((s.n*s.m:ℕ):ℝ)^3) :
    ∃ x a b, follows o (singles s) s.pos (singles_area s) x ∧
      Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * B s ∧
      (∀ y U, RealTimes.Rectangular s.p y s.m s.n U → 0 ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U) ∧
      ((other x + scanCharge (singles s) +
        ∑ j, calls o (singles s) s.pos (singles_area s) x j : ℕ):ℝ) ≤
        factor ω M A * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  obtain ⟨x,a,b,h,r,t,z,c⟩ := one_run o (singles s) s.pos (singles_area s) le_rfl
    hn hm lo hi hM ha other aux
  exact ⟨x,a,b,h,r,t,(z _ le_rfl).1,fun _ _ hy hu => (z _ (real_lower (s:=s) hy hu)).1,c⟩

include hn hm lo hi hM ha in
theorem simultaneous
    (other : (ℕ → RunCuts.Piece s → ℤ) → ℕ)
    (aux : ∀ x, follows o (RunCuts.cuts s) (Compression.bounds s).1 (pieces_area s) x →
      (other x:ℝ) ≤ A * ((s.n*s.m:ℕ):ℝ)^3) :
    ∃ x a b, follows o (RunCuts.cuts s) (Compression.bounds s).1 (pieces_area s) x ∧
      Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * B s ∧
      (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((r s:ℝ)+2)) * B s ∧
      (∀ y U, RealTimes.Rectangular s.p y s.m s.n U → 0 ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((r s:ℝ)+2)) * U) ∧
      ((other x + scanCharge (RunCuts.cuts s) +
        ∑ j, calls o (RunCuts.cuts s) (Compression.bounds s).1 (pieces_area s) x j : ℕ):ℝ) ≤
        factor ω M A * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  obtain ⟨x,a,b,h,p,t,z,c⟩ := one_run o (RunCuts.cuts s)
    (Compression.bounds s).1 (pieces_area s) (Compression.bounds s).2.1 hn hm
    lo hi hM ha other aux
  have k : (K s:ℝ)+1 = (r s:ℝ)+2 := by unfold K; push_cast; ring
  rw [k] at z
  exact ⟨x,a,b,h,p,t,(z _ le_rfl).1,(z _ le_rfl).2,
    fun _ _ hy hu => z _ (real_lower (s:=s) hy hu),c⟩

end
end CurrentUpper.Charged

#print axioms CurrentUpper.Charged.machines
#print axioms CurrentUpper.Charged.simultaneous

