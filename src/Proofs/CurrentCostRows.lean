import CurrentCostActual
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

theorem cube (n : ℕ) : n^3 ≤ 8*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h : n < 4
    · interval_cases n <;> norm_num
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    rw [pow_succ 2]
    nlinarith [Nat.zero_le (z^3),Nat.zero_le (z^2)]

variable {s : Shop} {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] (d : Cuts s k I)
  (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)

def grouping (x : ℕ → I → ℤ) :=
  ∑ j : Fin (roundsFor k),
    let a := actual (data d hk area) j.val (x (j.val+1))
    (∑ i, (a.cells i).card)^2 + (rows a).card * (cols a).card

theorem grouping_bound (km : k ≤ s.m) (hn : 0 < s.n) (x : ℕ → I → ℤ) :
    grouping d hk area x ≤ 352*(s.n*s.m)^3 := by
  let N := s.n*s.m
  let q := roundsFor k
  let a := fun j : Fin q => actual (data d hk area) j.val (x (j.val+1))
  have qq : q^3 ≤ 32*N := by
    have r := cube q
    have w : 2^q ≤ 4*k := roundAt_size hk
    have p : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
    omega
  have step (j : Fin q) : ∑ i, ((a j).cells i).card ≤ N*q := by
    apply le_trans _ (Nat.mul_le_mul_right _ (incidence d))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    simp only [a,actual,data,measured]
    split
    · apply card_image_le.trans
      rw [card_product,card_range]
      exact Nat.mul_le_mul_left _ (by have := j.isLt; omega)
    simp
  have x1 : ∑ j, (∑ i, ((a j).cells i).card)^2 ≤ 32*N^3 := by
    apply (sum_le_sum (fun j _ => Nat.pow_le_pow_left (step j) 2)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    calc
      _ = q^3*N^2 := by ring
      _ ≤ 32*N*N^2 := Nat.mul_le_mul_right _ qq
      _ = _ := by ring
  let v := fun j : Fin q => max 1 (cols (a j)).card
  have b : ∑ j, v j ≤ 160*N := total_cols d hk area km hn
  have x2 : ∑ j, (rows (a j)).card * (cols (a j)).card ≤ 320*N^3 := by
    have per (j) : (rows (a j)).card * (cols (a j)).card ≤ 2*N^2 * v j :=
      Nat.mul_le_mul (row_count d km (Greedy.plan d hk area).block j.val j.isLt _).2
        (le_max_right _ _)
    apply (sum_le_sum (fun j _ => per j)).trans
    rw [← mul_sum]
    exact (Nat.mul_le_mul_left _ b).trans (le_of_eq (by ring))
  unfold grouping
  dsimp only
  rw [sum_add_distrib]
  exact (Nat.add_le_add x1 x2).trans (le_of_eq (by unfold N; ring))

variable {ω M : ℝ} (o : Solver ω M)

/-- The residual counter now excludes both scan transitions and the
    pairwise row grouping / dense matrix initialization. -/
theorem with_grouping (km : k ≤ s.m) (hn : 0 < s.n) (size : 2 ≤ s.m)
    (lo : 2 < ω) (hi : ω < 593/250) (hm : 0 ≤ M)
    {A : ℝ} (ha : 0 ≤ A) (extra : (ℕ → I → ℤ) → ℕ)
    (aux : ∀ x, follows o d hk area x → (extra x:ℝ) ≤ A * ((s.n*s.m:ℕ):ℝ)^3) :
    ∃ x a b, follows o d hk area x ∧ Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      (∀ U : ℝ, (B s:ℝ) ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((k:ℝ)+1)) * U) ∧
      ((extra x + grouping d hk area x + scanCharge d + ∑ j, calls o d hk area x j : ℕ):ℝ) ≤
        factor ω M (A+352) * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  apply one_run o d hk area km hn size lo hi hm
    (show 0 ≤ A+352 by positivity) (fun x => extra x + grouping d hk area x)
  intro x hx
  rw [Nat.cast_add,add_mul]
  exact add_le_add (aux x hx) (by exact_mod_cast grouping_bound d hk area km hn x)

end
end CurrentUpper.Charged

#print axioms CurrentUpper.Charged.with_grouping

