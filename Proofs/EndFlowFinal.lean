import EndFlowCost

/-! Joint conclusion. The separate overhead hypothesis covers only
    operations outside the listed counters. In particular, a complete
    program still has to provide its enumeration, tie resolution,
    matrix arithmetic and remaining bookkeeping costs. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


open FlowShop FlowShop.Compose FlowShop.RealTimes
variable {s : Shop}

/-- Counts for the address sets read during expansion. -/
def expand (s : Shop) (f : Signs s) :=
  (∑ j ∈ range s.n, (shorts s j).card * A s) +
  (∑ j ∈ range s.n, ∑ z ∈ keys s j, (support s j z).card) +
    ((build s).stamps ((build s).clk f 0) 0).card * A s * s.m

theorem expand_est (s : Shop) (hn : 0 < s.n) {f : Signs s}
    (h : (build s).Certificate ((build s).clk f 0)) :
    expand s f ≤ 125 * (s.n*s.m)^2 := by
  have count := h.count 0
  rw [pow_zero,mul_one] at count
  have cap : D s * A s ≤ 20*s.m :=
    size_product (bounds s).1 (bounds s).2.1 (D_limits s).2
  have y := Nat.mul_le_mul_right (A s) count
  rw [mul_assoc 6] at y
  have z : ((build s).stamps ((build s).clk f 0) 0).card * A s ≤ 6*(20*s.m) :=
    y.trans (Nat.mul_le_mul_left _ cap)
  have lo : s.m ≤ s.n*s.m := Nat.le_mul_of_pos_left _ hn
  have b := Nat.mul_le_mul (z.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ lo))) lo
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Compression.colors s) (updates s)) b)
  have l : s.n*s.m ≤ (s.n*s.m)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hn s.pos)
  nlinarith

def countedWork (s : Shop) (f : Signs s) :=
  setup s f + (∑ l, rows s f l * cols s l) + expand s f

theorem counted_bound (s : Shop) (hn : 0 < s.n) {f : Signs s}
    (h : (build s).Certificate ((build s).clk f 0)) :
    countedWork s f ≤ 225 * (s.n*s.m)^3 := by
  apply le_trans (Nat.add_le_add (Nat.add_le_add (setup_bound s hn f) (entries s f))
    (expand_est s hn h))
  have b := Nat.pow_le_pow_right (Nat.mul_pos hn s.pos) (by decide : 2 ≤ 3)
  omega

theorem one_run (s : Shop) (hn : 0 < s.n) (li : Signing) :
    ∃ (f : Signs s) (c : Colors ((build s).clk f 0)) (b : ℕ),
      (∀ L, 0 < L → L ≤ (build s).H → (build s).Good f L) ∧
      b = (∑ q ∈ frames ((build s).clk f 0), cost s q) ∧
      Schedule s.p (restore s.p (put c)) s.m s.n b ∧
      Rectangular s.p (fun i j => restore s.p (put c) i j) s.m s.n b ∧
      b ≤ factor s * B s ∧
      (∀ x U, Rectangular s.p x s.m s.n U → 0 ≤ U → ThreeBounds s b U) ∧
      countedWork s f ≤ 225*(s.n*s.m)^3 ∧
      ∀ (calls : Round s → ℕ) (ω M U : ℝ) (other : ℕ),
        2 < ω → ω < 593/250 → 0 ≤ M → 0 ≤ U →
        (∀ i, (calls i:ℝ) ≤ M*((rows s f i:ℝ)*cols s i +
          (cols s i:ℝ)^(ω+2)*Real.log (2*(cols s i:ℝ))^3)) →
        (other:ℝ) ≤ U*((s.n*s.m:ℕ):ℝ)^3 →
        ((countedWork s f + other + ∑ i, calls i : ℕ):ℝ) ≤
          (225+U + M*(1*20 + OperationCount.factor ω * (20:ℝ)^OperationCount.exponent)) *
            ((s.n*s.m:ℕ):ℝ)^OperationCount.exponent := by
  obtain ⟨f,h,g⟩ := sparse_batches s li
  have a := schedule h (goodColors h)
  have w := counted_bound s hn h
  refine ⟨f,goodColors h,_,g,rfl,a,real_feasible a,makespan h,
    fun _ _ => three (makespan h),w,?_⟩
  intro calls ω M U other lo hi hm hu pay rem
  apply actual_operations f calls hn lo hi hm (by positivity) pay
  rw [Nat.cast_add,add_mul]
  exact add_le_add (by exact_mod_cast w) rem


end
end FlowShop.Whole

