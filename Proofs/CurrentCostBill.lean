import CurrentCostSolver
import CurrentCostFinish
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {ω M : ℝ} (o : Solver ω M) {s : Shop} {k : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] (d : Cuts s k I)
  (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)

def calls (x : ℕ → I → ℤ) (j : Fin (roundsFor k)) :=
  (invoke o (actual (data d hk area) j.val (x (j.val+1)))).2

def factor (ω M A : ℝ) :=
  (A+160) + M*(2*160 + OperationCount.factor ω*(160:ℝ)^OperationCount.exponent)

/-- The residual overhead excludes the greedy scans and the balancing
    calls. Its cubic bound is a separate computational-model premise. -/
theorem bill (km : k ≤ s.m) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M)
    {A : ℝ} {extra : ℕ} (ha : 0 ≤ A)
    (aux : (extra:ℝ) ≤ A * ((s.n*s.m:ℕ):ℝ)^3) (x : ℕ → I → ℤ) :
    ((extra + scanCharge d + ∑ j, calls o d hk area x j : ℕ):ℝ) ≤
      factor ω M A * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  let mat := fun j : Fin (roundsFor k) => actual (data d hk area) j.val (x (j.val+1))
  let u := fun j => (rows (mat j)).card
  let v := fun j => max 1 (cols (mat j)).card
  have vr : ∑ j, (v j:ℝ) ≤ 160*((s.n*s.m:ℕ):ℝ) := by
    have z : ∑ j, v j ≤ 160*(s.n*s.m) := total_cols d hk area km hn
    exact_mod_cast z
  have ur (j) : (u j:ℝ) ≤ 2*((s.n*s.m:ℕ):ℝ)^2 := by
    have z : u j ≤ 2*(s.n*s.m)^2 :=
      (row_count d km (Greedy.plan d hk area).block j.val j.isLt (x (j.val+1))).2
    exact_mod_cast z
  have price (j : Fin (roundsFor k)) :
      (calls o d hk area x j:ℝ) ≤ M*((u j:ℝ)*v j + (v j:ℝ)^(ω+2)*Real.log (2*(v j:ℝ))^3) := by
    have h : Legal (mat j) :=
      actual_legal (asPrepared d hk km (Greedy.plan d hk area)).partition j.isLt _
    have z := (certified o h).2
    simp only [charge] at z
    simpa only [v,Nat.cast_max,Nat.cast_one] using z
  have scanN : scanCharge d ≤ 160*(s.n*s.m)^3 := by
    have p : s.m ≤ s.n*s.m := Nat.le_mul_of_pos_left _ hn
    have z : 0 < s.n*s.m := Nat.mul_pos hn s.pos
    refine (scan_cost d km area).trans ?_
    rw [mul_assoc,pow_succ,sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ z) p)
  have fixed : ((extra+scanCharge d : ℕ):ℝ) ≤ (A+160)*((s.n*s.m:ℕ):ℝ)^3 := by
    rw [Nat.cast_add,add_mul]
    exact add_le_add aux (by exact_mod_cast scanN)
  exact OperationCount.total_operations u v (calls o d hk area x)
    hn s.pos lo hi (U:=2) (B:=160) (A:=A+160) (by norm_num) (by norm_num) hm
    (by positivity) (fun _ => le_max_left _ _) ur vr price fixed

def follows (x : ℕ → I → ℤ) :=
  let b := data d hk area
  x (roundsFor k) = (Greedy.plan d hk area).initial ∧
  Run (roundsFor k) (actual b) x (fun j => sign o (actual b j (x (j+1))))

theorem one_run (km : k ≤ s.m) (hn : 0 < s.n) (size : 2 ≤ s.m)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M)
    {A : ℝ} (ha : 0 ≤ A) (extra : (ℕ → I → ℤ) → ℕ)
    (aux : ∀ x, follows o d hk area x → (extra x:ℝ) ≤ A * ((s.n*s.m:ℕ):ℝ)^3) :
    ∃ x a b, follows o d hk area x ∧ Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      (∀ U : ℝ, (B s:ℝ) ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((k:ℝ)+1)) * U) ∧
      ((extra x + scanCharge d + ∑ j, calls o d hk area x j : ℕ):ℝ) ≤
        factor ω M A * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  let p := asPrepared d hk km (Greedy.plan d hk area)
  obtain ⟨x,init,run⟩ := execute o (actual (data d hk area)) (roundsFor k)
    (fun _ h => actual_legal p.partition h) p.initial
  have h : follows o d hk area x := ⟨init,run⟩
  obtain ⟨a,b,h₁,h₂,h₃⟩ := quality p size init run
  exact ⟨x,a,b,h,h₁,h₂,h₃,bill o d hk area km hn lo hi hm ha (aux x h) x⟩

end
end CurrentUpper.Charged

