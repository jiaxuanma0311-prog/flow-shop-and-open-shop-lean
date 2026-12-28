import Batching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compress a rectangular integer flow-shop matrix. Machine indices
    start at zero. Zero entries participate in the minimum and in r
    before they are removed. -/
namespace FlowShop.Compression
open Finset FlowShop.Batching
noncomputable section

structure Shop where
  m : ℕ
  n : ℕ
  pos : 0 < m
  p : ℕ → ℕ → ℕ

variable (s : Shop)

def B := max ((range s.n).sup (fun j => ∑ i ∈ range s.m, s.p i j))
  ((range s.m).sup (fun i => ∑ j ∈ range s.n, s.p i j))

def least (j : ℕ) :=
  (range s.m).inf' ⟨0,mem_range.mpr s.pos⟩ (fun i => s.p i j)

def prior (j i : ℕ) := ((range i).filter (fun k => least s j < s.p k j)).card
def r := (range s.n).sup (fun j => prior s j s.m)
def K := r s + 1
def A := up s.m (K s)

variable {s} {i j k z : ℕ}

theorem job_bound (hj : j < s.n) : ∑ i ∈ range s.m, s.p i j ≤ B s :=
  le_trans (Finset.le_sup (f:=fun y => ∑ i ∈ range s.m, s.p i y) (mem_range.mpr hj))
    (le_max_left _ _)

theorem machine_bound (hi : i < s.m) : ∑ j ∈ range s.n, s.p i j ≤ B s :=
  le_trans (Finset.le_sup (f:=fun x => ∑ j ∈ range s.n, s.p x j) (mem_range.mpr hi))
    (le_max_right _ _)

theorem entry_bound (hi : i < s.m) (hj : j < s.n) : s.p i j ≤ B s :=
  (single_le_sum (f:=fun x => s.p x j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans
    (job_bound hj)

theorem least_le (hi : i < s.m) (j : ℕ) : least s j ≤ s.p i j :=
  inf'_le (fun k => s.p k j) (mem_range.mpr hi)

theorem least_load (hj : j < s.n) : s.m * least s j ≤ B s := by
  have h := sum_le_sum (s:=range s.m) (fun i hi => least_le (mem_range.mp hi) j)
  simpa only [sum_const,card_range,smul_eq_mul] using h.trans (job_bound hj)

theorem long_count (s : Shop) (j : ℕ) : prior s j s.m < s.m := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' (s:=range s.m) ⟨0,mem_range.mpr s.pos⟩
    (fun i => s.p i j)
  have eq : least s j = s.p i j := h
  unfold prior
  apply lt_of_lt_of_eq _ (card_range _)
  apply card_lt_card
  refine ⟨filter_subset _ _, fun bad => ?_⟩
  have lt := (mem_filter.mp (bad hi)).2
  exact (lt_irrefl _ (eq ▸ lt : s.p i j < s.p i j))

theorem bounds (s : Shop) : 0 < K s ∧ K s ≤ s.m ∧ 0 < A s ∧
    s.m ≤ K s * A s ∧ K s * A s < 2*s.m := by
  have hk : 0 < K s := Nat.succ_pos _
  have small : r s ≤ s.m-1 := by
    apply Finset.sup_le
    intro j _
    have := long_count s j
    omega
  have hm := s.pos
  have km : K s ≤ s.m := by unfold K; omega
  have t := ceil_spec s.m (K s) hk
  change s.m ≤ A s * K s ∧ A s * K s < s.m + K s at t
  rw [Nat.mul_comm] at t
  have ha : 0 < A s := by
    by_contra! h
    rw [show A s = 0 by omega,Nat.mul_zero] at t
    omega
  exact ⟨hk,km,ha,t.1,by omega⟩

theorem group_lt (hi : i < s.m) : i / A s < K s :=
  (Nat.div_lt_iff_lt_mul (bounds s).2.2.1).mpr (hi.trans_le (bounds s).2.2.2.1)

theorem prior_mono (s : Shop) (j : ℕ) {i k : ℕ} (h : i ≤ k) :
    prior s j i ≤ prior s j k :=
  card_le_card (filter_subset_filter _ (range_mono h))

theorem prior_step (s : Shop) (j i : ℕ) :
    prior s j (i+1) = prior s j i + (if least s j < s.p i j then 1 else 0) := by
  unfold prior
  rw [range_add_one,filter_insert]
  split <;> simp [*]

/-- Group boundaries advance the path index by one. Each long
    operation takes an extra index on each side, isolating it. -/
def owner (s : Shop) (j i : ℕ) := i / A s + prior s j i + prior s j (i+1)

theorem order (s : Shop) (j : ℕ) {i k : ℕ} (h : i ≤ k) :
    owner s j i ≤ owner s j k :=
  Nat.add_le_add (Nat.add_le_add (Nat.div_le_div_right h) (prior_mono s j h))
    (prior_mono s j (Nat.succ_le_succ h))

theorem same_group (e : owner s j i = owner s j k) : i/A s = k/A s := by
  have aux {a b : ℕ} (h : a ≤ b) (eq : owner s j a = owner s j b) :
      a/A s = b/A s := by
    have t := prior_mono s j h
    have u := prior_mono s j (show a+1 ≤ b+1 by omega)
    have v := Nat.div_le_div_right (c:=A s) h
    unfold owner at eq
    omega
  rcases le_total i k with h|h
  · exact aux h e
  · exact (aux h e.symm).symm

theorem distinct_short (hi : i < s.m) (hk : k < s.m) (lt : i < k)
    (e : owner s j i = owner s j k) : s.p i j = least s j ∧ s.p k j = least s j := by
  have h := prior_mono s j (show i+1 ≤ k from lt)
  have t := prior_step s j i
  have u := prior_step s j k
  have a := least_le hi j
  have b := least_le hk j
  have g := same_group e
  unfold owner at e
  split_ifs at t u <;> omega

def active (s : Shop) (j : ℕ) := (range s.m).filter (fun i => 0 < s.p i j)
def keys (s : Shop) (j : ℕ) := (active s j).image (owner s j)
def support (s : Shop) (j z : ℕ) := (active s j).filter (fun i => owner s j i = z)

theorem mem_support : i ∈ support s j z ↔ i < s.m ∧ 0 < s.p i j ∧ owner s j i = z := by
  simp [support,active,and_assoc]

theorem runs (h : z ∈ keys s j) : (support s j z).Nonempty := by
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩

theorem belongs (hi : i < s.m) (hp : 0 < s.p i j) :
    owner s j i ∈ keys s j ∧ i ∈ support s j (owner s j i) :=
  ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hi,hp⟩),
   mem_support.mpr ⟨hi,hp,rfl⟩⟩

theorem key_count (hj : j < s.n) : (keys s j).card ≤ K s + 2*r s := by
  apply le_trans _ (card_range (K s + 2*r s)).le
  apply card_le_card
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hm := mem_range.mp (mem_filter.mp hi).1
  have p := prior_mono s j (show i+1 ≤ s.m from hm)
  have q := prior_mono s j hm.le
  have a : prior s j s.m ≤ r s := le_sup (f:=fun k => prior s k s.m) (mem_range.mpr hj)
  have g := group_lt hm
  rw [mem_range,owner]
  omega

theorem constant_duration (hi : i ∈ support s j z) (hk : k ∈ support s j z) :
    s.p i j = s.p k j ∧ (i ≠ k → s.p i j = least s j) := by
  obtain ⟨a,_,e⟩ := mem_support.mp hi
  obtain ⟨b,_,f⟩ := mem_support.mp hk
  rcases lt_trichotomy i k with l | l | l
  · obtain ⟨u,v⟩ := distinct_short a b l (e.trans f.symm)
    exact ⟨u.trans v.symm,fun _ => u⟩
  · subst k; simp
  · obtain ⟨v,u⟩ := distinct_short b a l (f.trans e.symm)
    exact ⟨u.trans v.symm,fun _ => u⟩

theorem support_width (s : Shop) (j z : ℕ) : (support s j z).card ≤ A s := by
  apply le_trans _ (card_range (A s)).le
  apply card_le_card_of_injOn (fun i => i % A s)
  · exact fun i _ => mem_range.mpr (Nat.mod_lt _ (bounds s).2.2.1)
  · intro i hi k hk e
    have eq := same_group ((mem_support.mp hi).2.2.trans (mem_support.mp hk).2.2.symm)
    change i % A s = k % A s at e
    exact (Nat.mod_add_div i (A s)).symm.trans (by rw [e,eq,Nat.mod_add_div])

/-- No machine is skipped inside a composite. If the minimum
    processing time vanishes, every active fiber is a singleton. -/
theorem contiguous {x : ℕ} (hi : i ∈ support s j z) (hk : k ∈ support s j z)
    (lo : i ≤ x) (up : x ≤ k) : x ∈ support s j z := by
  by_cases eq : i = k
  · rw [show x = i by omega]; exact hi
  have a := mem_support.mp hi
  have b := mem_support.mp hk
  have pos : 0 < least s j := ((constant_duration hi hk).2 eq) ▸ a.2.1
  have hx := up.trans_lt b.1
  exact mem_support.mpr ⟨hx, pos.trans_le (least_le hx j),
    ((order s j up).trans b.2.2.le).antisymm (a.2.2.ge.trans (order s j lo))⟩

structure Part (s : Shop) where
  job : ℕ
  key : ℕ
  ok : job < s.n
  valid : key ∈ keys s job

def part (hj : j < s.n) (h : z ∈ keys s j) : Part s := ⟨j,z,hj,h⟩

namespace Part

variable (o : Part s)

def machines := support s o.job o.key
theorem nonempty : o.machines.Nonempty := runs o.valid
def first := o.machines.min' o.nonempty
def last := o.machines.max' o.nonempty
def duration := s.p o.first o.job
def base := A s * (o.first / A s)
def segment : Segment := ⟨o.first-o.base, o.last-o.base, o.duration⟩
def Short := o.duration = least s o.job

theorem left : o.first ∈ support s o.job o.key := min'_mem _ o.nonempty
theorem right : o.last ∈ support s o.job o.key := max'_mem _ o.nonempty
theorem positive : 0 < o.duration := (mem_support.mp o.left).2.1
theorem bound : o.duration ≤ B s := entry_bound (mem_support.mp o.left).1 o.ok
theorem time (hi : i ∈ o.machines) : o.duration = s.p i o.job :=
  (constant_duration o.left hi).1

theorem interval : i ∈ o.machines ↔ o.first ≤ i ∧ i ≤ o.last := by
  constructor
  · intro h
    exact ⟨min'_le _ _ h,le_max' _ _ h⟩
  · exact fun h => contiguous o.left o.right h.1 h.2

theorem singleton (h : ¬o.Short) : o.machines = {o.first} := by
  ext x
  rw [mem_singleton]
  constructor
  · intro hx
    exact Classical.byContradiction (fun e => h ((constant_duration o.left hx).2 (Ne.symm e)))
  · rintro rfl
    exact o.left

theorem before : o.base ≤ o.first := by
  unfold base
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem after : o.last < o.base + A s := by
  have e := same_group ((mem_support.mp o.left).2.2.trans (mem_support.mp o.right).2.2.symm)
  have h := Nat.mod_lt o.last (bounds s).2.2.1
  have id := Nat.div_add_mod o.last (A s)
  unfold base
  rw [e]
  omega

theorem covers (x : ℕ) : Covers o.segment x ↔ o.base+x ∈ o.machines := by
  rw [interval]
  change o.first-o.base ≤ x ∧ x ≤ o.last-o.base ↔ _
  have h := o.before
  have a := (o.interval.mp o.left).2
  omega

theorem fits (h : o.Short) : Fits (A s) (B s/s.m) o.segment := by
  have l := (o.interval.mp o.left).2
  refine ⟨Nat.sub_le_sub_right l o.base,?_,?_⟩
  · change o.last-o.base < A s
    have := o.after
    have := (bounds s).2.2.1
    omega
  · apply (Nat.le_div_iff_mul_le s.pos).mpr
    change o.duration * s.m ≤ B s
    rw [show o.duration = least s o.job from h,Nat.mul_comm]
    exact least_load o.ok

theorem weight_eq (x : ℕ) : weight o.segment x =
    if o.base+x ∈ o.machines then s.p (o.base+x) o.job else 0 := by
  change (if o.segment.lo ≤ x ∧ x ≤ o.segment.hi then o.duration else 0) = _
  have eq := o.covers x
  unfold Covers at eq
  simp only [eq]
  split
  · exact o.time (by assumption)
  · rfl

end Part

end
end FlowShop.Compression
