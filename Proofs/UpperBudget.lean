import UpperRound

namespace CurrentUpper
open Finset FlowShop FlowShop.Compression
noncomputable section
variable {I : Type} [Fintype I] {s : Shop} {k : ℕ}

abbrev itemExponent (d : Cuts s k I) (i : I) := roundAt (B s) k (d.item i).p
abbrev roundsFor (k : ℕ) := 1+Nat.clog 2 k

def sameJob (d : Cuts s k I) (i : I) :=
  univ.filter fun t => (d.item t).job = (d.item i).job

def baseLength (d : Cuts s k I) (i : I) : ℕ :=
  ∑ t ∈ sameJob d i, if (d.item t).lo ≤ (d.item i).lo then 2^itemExponent d t else 0

def priorGaps (lab : ℕ → I → ℕ) (k : ℕ) (i : I) : ℕ :=
  ∑ j ∈ range (roundsFor k), 2^j * lab j i

def coord (d : Cuts s k I) (lab : ℕ → I → ℕ) (i : I) : ℕ :=
  2 * baseLength d i + priorGaps lab k i

theorem coord_cap (d : Cuts s k I) (lab : ℕ → I → ℕ) (_hk : 0 < k)
    (hsum : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
    (low : ∀ j < roundsFor k, ∀ i, (lab j i : ℝ) ≤
      2 * (∑ t ∈ sameJob d i, atScale (itemExponent d t) j))
    (i : I) : coord d lab i ≤ 168*k := by
  have pref : (baseLength d i:ℝ) ≤ 6*k := by
    unfold baseLength
    push_cast
    apply le_trans _ (hsum i)
    apply sum_le_sum
    intro t _
    split <;> first | exact le_rfl | positivity
  have mass : (∑ j ∈ range (roundsFor k), (2:ℝ)^j *
      (∑ t ∈ sameJob d i, atScale (itemExponent d t) j)) ≤ 13*(6*k) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hsum i) (by norm_num : (0:ℝ) ≤ 13))
    rw [mul_sum]
    exact sum_le_sum fun t _ => weighted_cap _ _
  have step : (priorGaps lab k i : ℝ) ≤ 2*(13*(6*k)) := by
    unfold priorGaps
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have mul := mul_le_mul_of_nonneg_left (low j (mem_range.mp hj) i)
      (by positivity : 0 ≤ (2:ℝ)^j)
    linarith
  have bound : (coord d lab i:ℝ) ≤ 168*k := by
    unfold coord
    push_cast
    linarith
  exact_mod_cast bound

theorem base_step (d : Cuts s k I) (i t : I) (job : (d.item i).job = (d.item t).job)
    (lt : (d.item i).lo < (d.item t).lo) :
    baseLength d i + 2^itemExponent d t ≤ baseLength d t := by
  classical
  have same : sameJob d i = sameJob d t := by simp only [sameJob,job]
  have self : t ∈ sameJob d t := by simp [sameJob]
  have one : 2^itemExponent d t =
      ∑ v ∈ sameJob d t, if v = t then 2^itemExponent d v else (0:ℕ) := by simp [self]
  unfold baseLength
  rw [same,one,←sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases h : v = t
  · subst v
    simp [Nat.not_le.mpr lt]
  · simp only [if_neg h,add_zero]
    split_ifs <;> first | exact Nat.zero_le _ | omega

omit [Fintype I] in
theorem item_order (d : Cuts s k I) (i t : I) (ne : i ≠ t)
    (job : (d.item i).job = (d.item t).job) (a b : ℕ)
    (ha : hits (d.item i) a) (hb : hits (d.item t) b) (ab : a < b) :
    (d.item i).lo < (d.item t).lo := by
  by_contra! h
  exact ne (d.unique i t a ((d.cover i a).1 ha)
    ((d.cover t a).1 ⟨le_trans h ha.1,le_trans ab.le hb.2⟩) job)

def tagged (d : Cuts s k I) (lab : ℕ → I → ℕ) (j : ℕ) (i : I) :=
  ((d.item i).job, lab j i)

omit [Fintype I] in
theorem charged_gaps (d : Cuts s k I) (lab : ℕ → I → ℕ) (i t : I)
    (job : (d.item i).job = (d.item t).job)
    (le : ∀ j < roundsFor k, lab j i ≤ lab j t) :
    priorGaps lab k i +
      reserve (fun j => decide (tagged d lab j i ≠ tagged d lab j t)) (roundsFor k) ≤
      priorGaps lab k t := by
  unfold priorGaps reserve
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have low := le j (mem_range.mp hj)
  simp only [tagged,job,ne_eq,Prod.mk.injEq,true_and,decide_eq_true_eq]
  split
  next h =>
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  next => simp [Nat.mul_le_mul_left _ low]

def plan_of_labels (d : Cuts s k I) (lab : ℕ → I → ℕ) (hk : 0 < k)
    (hsum : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
    (low : ∀ j < roundsFor k, ∀ i, (lab j i : ℝ) ≤
      2 * (∑ t ∈ sameJob d i, atScale (itemExponent d t) j))
    (mono : ∀ j < roundsFor k, ∀ i t, (d.item i).job = (d.item t).job →
      (d.item i).lo < (d.item t).lo → lab j i ≤ lab j t)
    (weight : ∀ j < roundsFor k, ∀ a b : ℕ,
      (∑ i, if (d.item i).job = a ∧ lab j i = b then atScale (itemExponent d i) j else 0) ≤ 1) :
    BlockPlan d (ℕ × ℕ) where
  block := tagged d lab
  initial := fun i => coord d lab i
  job := fun _ _ _ _ h => (Prod.mk.inj h).1
  weight := by
    intro j hj b
    rcases b with ⟨a,c⟩
    simpa only [tagged,Prod.mk.injEq] using weight j hj a c
  zero := fun _ => Int.ofNat_nonneg _
  cap := by
    intro i
    simpa only [Int.toNat_natCast] using coord_cap d lab hk hsum low i
  spacing := by
    intro i t ne job a b ha hb ab
    have ord := item_order d i t ne job a b ha hb ab
    have pref := base_step d i t job ord
    have jump := charged_gaps d lab i t job (fun j hj => mono j hj i t job ord)
    simp only [Int.toNat_natCast,measured,coord]
    unfold itemExponent roundsFor at *
    omega

def finite_plan_of_labels (d : Cuts s k I) (lab : ℕ → I → ℕ) (hk : 0 < k)
    (hsum : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
    (low : ∀ j < roundsFor k, ∀ i, (lab j i : ℝ) ≤
      2 * (∑ t ∈ sameJob d i, atScale (itemExponent d t) j))
    (mono : ∀ j < roundsFor k, ∀ i t, (d.item i).job = (d.item t).job →
      (d.item i).lo < (d.item t).lo → lab j i ≤ lab j t)
    (weight : ∀ j < roundsFor k, ∀ a b : ℕ,
      (∑ i, if (d.item i).job = a ∧ lab j i = b then atScale (itemExponent d i) j else 0) ≤ 1) :
    BlockPlan d (Fin s.n × Fin (168*k+1)) := by
  let old := plan_of_labels d lab hk hsum low mono weight
  let tag : ℕ → I → Fin s.n × Fin (168*k+1) := fun j i =>
    (⟨(d.item i).job,d.source i⟩,⟨lab j i % (168*k+1), Nat.mod_lt _ (by omega)⟩)
  have bounded (j : ℕ) (hj : j < roundsFor k) (i : I) : lab j i < 168*k+1 := by
    have gh : 2^j * lab j i ≤ priorGaps lab k i :=
      single_le_sum (f:=fun j => 2^j*lab j i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
    have small : lab j i ≤ 2^j*lab j i := Nat.le_mul_of_pos_left _ (by positivity)
    have cap := coord_cap d lab hk hsum low i
    unfold coord at cap
    omega
  have iffTag (j : ℕ) (hj : j < roundsFor k) (i : I) (b : Fin s.n × Fin (168*k+1)) :
      tag j i = b ↔ old.block j i = (b.1.val,b.2.val) := by
    rcases b with ⟨a,c⟩
    change tag j i = (a,c) ↔ ((d.item i).job,lab j i) = (a.val,c.val)
    unfold tag
    simp only [Prod.mk.injEq,Fin.ext_iff,Nat.mod_eq_of_lt (bounded j hj i)]
  refine ⟨tag,old.initial,?_,?_,old.zero,old.cap,?_⟩
  · intro j hj i t eq
    exact congrArg (fun b : Fin s.n × Fin (168*k+1) => b.1.val) eq
  · intro j hj b
    simp_rw [iffTag j hj]
    exact old.weight j hj _
  · intro i t ne job a b ha hb ab
    have r := old.spacing i t ne job a b ha hb ab
    have jump : reserve (fun j => decide (tag j i ≠ tag j t)) (roundsFor k) =
        reserve (fun j => decide (old.block j i ≠ old.block j t)) (roundsFor k) := by
      unfold reserve
      apply sum_congr rfl
      intro j hj
      have both : tag j i = tag j t ↔ old.block j i = old.block j t := by
        have hi := iffTag j (mem_range.mp hj) i (tag j t)
        have ht := (iffTag j (mem_range.mp hj) t (tag j t)).mp rfl
        rw [ht]
        exact hi
      simp only [ne_eq,decide_eq_true_eq,both]
    simp only [measured] at r ⊢
    unfold roundsFor at jump
    rw [jump]
    exact r

end
end CurrentUpper
