import CallFlows

/-! Randomized upper-tail reset on the actual outcome space. The clock
has T+2 values, including the timeout. Strict CDF thresholds are arbitrary
natural numbers. The state space of the seed is unrestricted. -/
namespace FlowShop.ResetKernel

open Finset
noncomputable section

variable {Ω : Type} {T : ℕ}

def cdf (w : Ω → ℝ) (y : Ω → Fin (T+2)) (u : ℕ) : ℝ :=
  ∑' z, if (y z).val < u then w z else 0

def atom (F : ℕ → ℝ) (i : ℕ) := F (i+1) - F i

/-- Keep a common fraction of all seeds with the same endpoint.
At an empty atom we set the retained fraction to zero. -/
def keepProb (F : ℕ → ℝ) (ε : ℝ) (i : ℕ) : ℝ :=
  CallFlows.kept F ε i / atom F i

def resetProb (F : ℕ → ℝ) (ε : ℝ) (i : ℕ) : ℝ := 1 - keepProb F ε i

def weight (w : Ω → ℝ) (y : Ω → Fin (T+2)) (ε : ℝ) (z : Ω × Bool) : ℝ :=
  w z.1 * (if z.2 then resetProb (cdf w y) ε (y z.1).val
           else keepProb (cdf w y) ε (y z.1).val)

def output (t : Fin (T+2)) (y : Ω → Fin (T+2)) (z : Ω × Bool) :=
  if z.2 then t else y z.1

variable {w : Ω → ℝ} {y : Ω → Fin (T+2)} {ε : ℝ}

theorem cdf_hasSum (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (u : ℕ) :
    HasSum (fun z => if (y z).val < u then w z else 0) (cdf w y u) :=
  (Summable.of_nonneg_of_le (fun z => by split <;> simp [hw])
    (fun z => by split <;> simp [hw]) one.summable).hasSum

theorem cdf_zero (w : Ω → ℝ) (y : Ω → Fin (T+2)) : cdf w y 0 = 0 := by
  simp [cdf]

theorem cdf_top (one : HasSum w 1) (y : Ω → Fin (T+2)) :
    cdf w y (T+2) = 1 := by
  simpa [cdf] using (show (∑' z, if (y z).val < T+2 then w z else 0) = 1 from
    (one.congr_fun (fun z => if_pos (y z).isLt)).tsum_eq)

theorem cdf_mono (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) :
    Monotone (cdf w y) := by
  intro i j ij
  apply hasSum_le _ (cdf_hasSum hw one _) (cdf_hasSum hw one _)
  intro z
  by_cases a : (y z).val < i
  · rw [if_pos a,if_pos (lt_of_lt_of_le a ij)]
  · rw [if_neg a]
    split <;> simp [hw]

theorem original_atom (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (i : ℕ) :
    HasSum (fun z => if (y z).val = i then w z else 0) (atom (cdf w y) i) := by
  refine ((cdf_hasSum (y:=y) hw one (i+1)).sub (cdf_hasSum (y:=y) hw one i)).congr_fun ?_
  intro z
  rcases Nat.lt_trichotomy (y z).val i with h | h | h
  · simp [h,ne_of_lt h,show (y z).val < i+1 by omega]
  · simp [h]
  · simp [ne_of_gt h,show ¬ (y z).val < i+1 by omega,not_lt_of_ge h.le]

/- The next statements use only the marginal CDF. They apply to
normalized endpoint distributions before introducing any seed space. -/
variable {F : ℕ → ℝ}

theorem split_atom (mono : Monotone F) (ε : ℝ) (i : ℕ) :
    0 ≤ keepProb F ε i ∧ keepProb F ε i ≤ 1 ∧
    atom F i * keepProb F ε i = CallFlows.kept F ε i := by
  obtain ⟨lo,hi⟩ := CallFlows.keep_bounds mono ε i
  change CallFlows.kept F ε i ≤ atom F i at hi
  rcases (lo.trans hi).eq_or_lt with h | h
  · have z : CallFlows.kept F ε i = 0 := le_antisymm (hi.trans h.ge) lo
    simp [keepProb,z]
  · refine ⟨div_nonneg lo h.le,(div_le_one h).mpr hi,?_⟩
    rw [keepProb,mul_comm,div_mul_cancel₀ _ h.ne']

theorem reset_bounds (mono : Monotone F) (ε : ℝ) (i : ℕ) :
    0 ≤ resetProb F ε i ∧ resetProb F ε i ≤ 1 ∧
    atom F i * resetProb F ε i = atom F i - CallFlows.kept F ε i := by
  obtain ⟨lo,hi,eq⟩ := split_atom mono ε i
  rw [resetProb,mul_sub,mul_one,eq]
  exact ⟨sub_nonneg.mpr hi,sub_le_self _ lo,rfl⟩

theorem endpoint_totals {n : ℕ} (mono : Monotone F) (zero : F 0 = 0) (top : F n = 1)
    (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    (∑ i ∈ range n, atom F i * keepProb F ε i) = 1-ε ∧
    (∑ i ∈ range n, atom F i * resetProb F ε i) = ε := by
  have p := CallFlows.reset_cdf zero hi n
  rw [top,min_eq_left (by linarith : 1 ≤ 1+ε)] at p
  have q : (∑ i ∈ range n, atom F i) = 1 := by
    unfold atom
    rw [sum_range_sub F,top,zero,sub_zero]
  simp only [fun i => (split_atom mono ε i).2.2,fun i => (reset_bounds mono ε i).2.2,
    sum_sub_distrib,q]
  constructor <;> linarith

/-- A proper split can occur at only one endpoint. Strictly higher
endpoints have no retained mass once any mass has been removed. -/
theorem upper_tail (mono : Monotone F) {i j : ℕ} (ij : i < j)
    (moved : 0 < atom F i * resetProb F ε i) :
    atom F j * keepProb F ε j = 0 := by
  rw [(reset_bounds mono ε i).2.2] at moved
  rw [(split_atom mono ε j).2.2]
  have hi : 1-ε ≤ F (i+1) := by
    by_contra! h
    rw [atom,CallFlows.kept,min_eq_left h.le,min_eq_left ((mono (Nat.le_succ i)).trans h.le)]
      at moved
    linarith
  have hj := hi.trans (mono (show i+1 ≤ j from ij))
  rw [CallFlows.kept,min_eq_right (hj.trans (mono (Nat.le_succ j))),min_eq_right hj,sub_self]

theorem pair_weight (w : Ω → ℝ) (y : Ω → Fin (T+2)) (ε : ℝ) (z : Ω) :
    weight w y ε (z,false) + weight w y ε (z,true) = w z := by
  simp only [weight,resetProb,Bool.false_eq_true,↓reduceIte]
  ring

theorem nonneg (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (_lo : 0 ≤ ε) (_hi : ε ≤ 1) :
    ∀ z, 0 ≤ weight w y ε z := by
  rintro ⟨z,b⟩
  cases b
  · exact mul_nonneg (hw z) (split_atom (cdf_mono hw one) ε _).1
  · exact mul_nonneg (hw z) (reset_bounds (cdf_mono hw one) ε _).1

theorem output_ge {t : Fin (T+2)} (hy : ∀ z, t ≤ y z) : ∀ z, t ≤ output t y z := by
  rintro ⟨z,b⟩
  cases b <;> simp [output,hy]


/- Splitting an arbitrary countable sum into its two branches. Using
the disjoint-union equivalence permits signed, integrable statistics. -/
def branches (Ω : Type) : (Ω ⊕ Ω) ≃ (Ω × Bool) where
  toFun
    | .inl x => (x,false)
    | .inr x => (x,true)
  invFun x := if x.2 then .inr x.1 else .inl x.1
  left_inv s := by cases s <;> rfl
  right_inv z := by obtain ⟨x,b⟩ := z; cases b <;> rfl

theorem join_branches {g : Ω × Bool → ℝ} {a b : ℝ}
    (u : HasSum (fun x => g (x,false)) a) (v : HasSum (fun x => g (x,true)) b) :
    HasSum g (a+b) := by
  apply (branches Ω).hasSum_iff.mp
  exact HasSum.sum (f:=g ∘ branches Ω) u v

theorem lift_sum (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (f : Ω → ℝ) {a : ℝ} (hs : HasSum (fun z => w z * f z) a) :
    HasSum (fun z => weight w y ε z * f z.1) a := by
  have n := nonneg (y:=y) hw one lo hi
  have first : Summable (fun z => weight w y ε (z,false) * f z) := by
    apply summable_abs_iff.mp
    refine Summable.of_nonneg_of_le (fun z => abs_nonneg _ ) ?_ hs.summable.abs
    intro z
    rw [abs_mul,abs_mul,abs_of_nonneg (n (z,false)),abs_of_nonneg (hw z)]
    exact mul_le_mul_of_nonneg_right
      (le_trans (le_add_of_nonneg_right (n (z,true))) (pair_weight w y ε z).le)
      (abs_nonneg _)
  obtain ⟨b,hb⟩ := first
  have last : HasSum (fun z => weight w y ε (z,true) * f z) (a-b) := by
    refine (hs.sub hb).congr_fun ?_
    intro z
    rw [← sub_mul,← pair_weight w y ε z,add_sub_cancel_left]
  have both := join_branches (g:=fun z => weight w y ε z * f z.1) hb last
  rwa [show b + (a-b) = a by ring] at both

theorem total (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    HasSum (weight w y ε) 1 := by
  simpa using lift_sum (y:=y) hw one lo hi (fun _ => 1) (a:=1) (by simpa)

theorem bounded_lift (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (lo : 0 ≤ ε) (hi : ε ≤ 1)
    (f : Ω → ℝ) {B : ℝ} (bd : ∀ z, |f z| ≤ B) :
    HasSum (fun z => weight w y ε z * f z.1) (∑' z, w z * f z) := by
  apply lift_sum hw one lo hi f
  apply Summable.hasSum
  refine summable_abs_iff.mp (Summable.of_nonneg_of_le (fun z => abs_nonneg _) ?_
    (one.mul_right B).summable)
  intro z
  rw [abs_mul,abs_of_nonneg (hw z)]
  exact mul_le_mul_of_nonneg_left (bd z) (hw z)

/- The retained mass at each endpoint and at each strict cutoff. -/
theorem keep_endpoint (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (ε : ℝ) (i : ℕ) :
    HasSum (fun z => if (y z).val = i then weight w y ε (z,false) else 0)
      (CallFlows.kept (cdf w y) ε i) := by
  have a := (original_atom (y:=y) hw one i).mul_right (keepProb (cdf w y) ε i)
  rw [(split_atom (cdf_mono hw one) ε i).2.2] at a
  refine a.congr_fun ?_
  intro x
  by_cases d : (y x).val = i <;> simp [d,weight]

theorem reset_endpoint (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (ε : ℝ) (i : ℕ) :
    HasSum (fun z => if (y z).val = i then weight w y ε (z,true) else 0)
      (atom (cdf w y) i - CallFlows.kept (cdf w y) ε i) := by
  have a := (original_atom (y:=y) hw one i).mul_right (resetProb (cdf w y) ε i)
  rw [(reset_bounds (cdf_mono hw one) ε i).2.2] at a
  refine a.congr_fun ?_
  intro x
  by_cases d : (y x).val = i <;> simp [d,weight]

theorem keep_prefix (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (ε : ℝ) (u : ℕ) :
    HasSum (fun z => if (y z).val < u then weight w y ε (z,false) else 0)
      (∑ i ∈ range u, CallFlows.kept (cdf w y) ε i) := by
  induction u with
  | zero => simp; exact hasSum_zero
  | succ i ih =>
    rw [sum_range_succ]
    refine (ih.add (keep_endpoint hw one ε i)).congr_fun ?_
    intro z
    rcases Nat.lt_trichotomy (y z).val i with h | h | h
    · simp [h,ne_of_lt h,show (y z).val < i+1 by omega]
    · simp [h]
    · simp [ne_of_gt h,show ¬ (y z).val < i+1 by omega,not_lt_of_ge h.le]

theorem keep_branch (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    HasSum (fun z => weight w y ε (z,false)) (1-ε) := by
  have p := keep_prefix (y:=y) hw one ε (T+2)
  have a := (endpoint_totals (cdf_mono hw one) (cdf_zero w y) (cdf_top one y) lo hi).1
  have eq : (∑ i ∈ range (T+2), CallFlows.kept (cdf w y) ε i) = 1-ε := by
    rw [← a]
    exact sum_congr rfl (fun i _ => (split_atom (cdf_mono hw one) ε i).2.2.symm)
  rw [eq] at p
  exact p.congr_fun (fun z => (if_pos (y z).isLt).symm)

theorem reset_branch (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    HasSum (fun z => weight w y ε (z,true)) ε := by
  have q := one.sub (keep_branch (y:=y) hw one lo hi)
  rw [sub_sub_cancel] at q
  refine q.congr_fun ?_
  intro z
  rw [← pair_weight w y ε z,add_sub_cancel_left]


theorem keep_mass (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    HasSum (fun z => weight w y ε z * (if z.2 then 0 else 1)) (1-ε) := by
  rw [← add_zero (1-ε)]
  apply join_branches
  · simpa using keep_branch (y:=y) hw one lo hi
  · simp
    exact hasSum_zero

theorem reset_mass (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1) (lo : 0 ≤ ε) (hi : ε ≤ 1) :
    HasSum (fun z => weight w y ε z * (if z.2 then 1 else 0)) ε := by
  rw [← zero_add ε]
  apply join_branches
  · simp
    exact hasSum_zero
  · simpa using reset_branch (y:=y) hw one lo hi

theorem output_le {t : Fin (T+2)} (hy : ∀ z, t ≤ y z) :
    ∀ z, output t y z ≤ y z.1 := by
  rintro ⟨z,b⟩
  cases b <;> simp [output,hy]

theorem cdf_output_sum (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1)
    (lo : 0 ≤ ε) (hi : ε ≤ 1) (t : Fin (T+2)) (u : ℕ) :
    HasSum (fun z => if (output t y z).val < u then weight w y ε z else 0)
      ((∑ i ∈ range u, CallFlows.kept (cdf w y) ε i) +
        (if t.val < u then ε else 0)) := by
  apply join_branches
  · exact keep_prefix hw one ε u
  · by_cases h : t.val < u
    · simpa [output,h] using reset_branch (y:=y) hw one lo hi
    · simp [output,h]
      exact hasSum_zero

theorem cdf_output (hw : ∀ z, 0 ≤ w z) (one : HasSum w 1)
    (lo : 0 ≤ ε) (hi : ε ≤ 1) {t : Fin (T+2)} (hy : ∀ z, t ≤ y z) (u : ℕ) :
    cdf (weight w y ε) (output t y) u =
      if t.val < u then min 1 (cdf w y u + ε) else 0 := by
  by_cases h : t.val < u
  · rw [if_pos h,cdf,(cdf_output_sum hw one lo hi t u).tsum_eq,if_pos h]
    exact CallFlows.reset_cdf (cdf_zero w y) hi u
  · rw [if_neg h,cdf]
    have outside (z : Ω × Bool) : ¬(output t y z).val < u :=
      not_lt_of_ge (le_trans (not_lt.mp h) (output_ge hy z))
    simp [outside]

end
end FlowShop.ResetKernel
