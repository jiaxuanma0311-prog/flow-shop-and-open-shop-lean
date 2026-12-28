import UpperSingles
import Mathlib.Data.Finset.Max
namespace CurrentUpper
open Finset FlowShop FlowShop.Multiscale FlowShop.Compression FlowShop.Whole
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {s : Shop} {k : ℕ}

namespace Midpoint
/- An alternative to maximal greedy blocks. Bucket each interval by
    twice the midpoint of its cumulative weight in the job. -/
variable (d : Cuts s k I)
def before (i : I) := univ.filter fun t =>
  (d.item t).job = (d.item i).job ∧ (d.item t).lo < (d.item i).lo
def w (j : ℕ) (i : I) := atScale (roundAt (B s) k (d.item i).p) j
def pre (j : ℕ) (i : I) := ∑ t ∈ before d i, w d j t
def center (j : ℕ) (i : I) := 2*pre d j i+w d j i
def bucket (j : ℕ) (i : I) := ⌊center d j i⌋₊

omit [Fintype I] in
theorem bounds (j : ℕ) (i : I) : 0 ≤ w d j i ∧ w d j i ≤ 1 := by
  unfold w atScale
  split
  · exact ⟨by unfold chargeWeight; positivity,weight_cap _⟩
  · exact ⟨le_rfl,by norm_num⟩

omit [Fintype I] in
theorem unique {i t : I} (job : (d.item i).job = (d.item t).job)
    (lo : (d.item i).lo = (d.item t).lo) : i=t := by
  have own (v : I) : (d.item v).lo ∈ d.machines v := by
    obtain ⟨u,h⟩ := d.some v
    obtain ⟨a,b⟩ := (d.cover _ _).mpr h
    exact (d.cover _ _).mp ⟨le_rfl,a.trans b⟩
  exact d.unique i t _ (own i) (by rw [lo]; exact own _) job

theorem nonneg (j : ℕ) (i : I) : 0 ≤ center d j i := by
  have h : 0 ≤ pre d j i := sum_nonneg (fun t _ => (bounds d j t).1)
  unfold center
  linarith [(bounds d j i).1]

theorem upto (j : ℕ) (i : I) :
    ∑ t ∈ insert i (before d i), w d j t = w d j i + pre d j i :=
  sum_insert (by simp [before])

theorem low (j : ℕ) (i : I) :
    (bucket d j i:ℝ) ≤ 2 * ∑ t ∈ univ.filter (fun t => (d.item t).job = (d.item i).job), w d j t := by
  let A := univ.filter (fun t => (d.item t).job = (d.item i).job)
  have sub : insert i (before d i) ⊆ A := by
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · simp [A]
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have m := sum_le_sum_of_subset_of_nonneg (f:=w d j) sub (fun t _ _ => (bounds d j t).1)
  rw [upto] at m
  apply (Nat.floor_le (nonneg d j i)).trans
  unfold center
  linarith [(bounds d j i).1]

theorem earlier (j : ℕ) {i t : I} (same : (d.item i).job = (d.item t).job)
    (lt : (d.item i).lo < (d.item t).lo) :
    w d j i + pre d j i ≤ pre d j t := by
  rw [← upto]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => (bounds d j a).1)
  intro a h
  rcases mem_insert.mp h with rfl|p
  · exact mem_filter.mpr ⟨mem_univ _,same,lt⟩
  · obtain ⟨u,v⟩ := (mem_filter.mp p).2
    exact mem_filter.mpr ⟨mem_univ _,u.trans same,v.trans lt⟩

theorem ordered (j : ℕ) (i t : I) (same : (d.item i).job = (d.item t).job)
    (lt : (d.item i).lo < (d.item t).lo) : bucket d j i ≤ bucket d j t := by
  apply Nat.floor_mono
  unfold center
  linarith [earlier d j same lt,(bounds d j i).1,(bounds d j t).1]

theorem weight (j a b : ℕ) :
    (∑ i, if (d.item i).job = a ∧ bucket d j i = b then w d j i else 0) ≤ 1 := by
  rw [← sum_filter]
  let A := univ.filter (fun i => (d.item i).job = a ∧ bucket d j i = b)
  change (∑ i ∈ A, w d j i) ≤ 1
  by_cases n : A.Nonempty
  · obtain ⟨l,hl,mn⟩ := exists_min_image A (fun i => (d.item i).lo) n
    obtain ⟨r,hr,mx⟩ := exists_max_image A (fun i => (d.item i).lo) n
    obtain ⟨jl,bl⟩ := (mem_filter.mp hl).2
    obtain ⟨jr,br⟩ := (mem_filter.mp hr).2
    have job := jl.trans jr.symm
    rcases (mn r hr).eq_or_lt with eq|lt
    · have one : A = {l} := by
        ext t
        rw [mem_singleton]
        refine ⟨fun ht => ?_, by rintro rfl; exact hl⟩
        exact unique d ((mem_filter.mp ht).2.1.trans jl.symm)
          (le_antisymm ((mx t ht).trans eq.ge) (mn t ht))
      rw [one,sum_singleton]
      exact (bounds d j l).2
    have sub : before d l ∪ A ⊆ insert r (before d r) := by
      intro t ht
      rcases mem_union.mp ht with p|p
      · obtain ⟨u,v⟩ := (mem_filter.mp p).2
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,u.trans job,v.trans lt⟩)
      · have e := (mem_filter.mp p).2.1.trans jr.symm
        rcases (mx t p).eq_or_lt with eq|q
        · exact mem_insert.mpr (Or.inl (unique d e eq))
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,e,q⟩)
    have dis : Disjoint (before d l) A :=
      disjoint_left.mpr fun t p q => (not_lt_of_ge (mn t q)) (mem_filter.mp p).2.2
    have h := sum_le_sum_of_subset_of_nonneg (f:=w d j) sub (fun t _ _ => (bounds d j t).1)
    rw [sum_union dis,upto] at h
    change pre d j l + _ ≤ _ at h
    have lo : (bucket d j l:ℝ) ≤ center d j l := Nat.floor_le (nonneg d j l)
    have hi : center d j r < (bucket d j r:ℝ)+1 := Nat.lt_floor_add_one _
    rw [bl] at lo
    rw [br] at hi
    unfold center at lo hi
    linarith [earlier d j job lt]
  · simp [not_nonempty_iff_eq_empty.mp n]
end Midpoint
end
end CurrentUpper
