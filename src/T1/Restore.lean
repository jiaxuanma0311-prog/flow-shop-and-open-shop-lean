import T1.Base
import Mathlib.Data.Finset.Max

namespace FinalT1
open Finset

/-! Observation 1. Here routes may have repeated machines, and the job
    and machine functions are independent of the order on the input array.
    Set ordered to false for open shops. The retained indices need not be
    re-numbered. Start times off the retained set are ignored. -/
namespace Visits

variable {N : ℕ} (job mac p : Fin N → ℕ)

/-- Horizon feasibility for real start times. Only pairs with two nonempty
    half-open intervals need a resource-disjointness test. -/
structure Valid (ordered : Bool) (keep : Fin N → Prop) (x : Fin N → ℝ) (U : ℝ) : Prop where
  nonneg : 0 ≤ U
  times : ∀ i, keep i → 0 ≤ x i ∧ x i + p i ≤ U
  order : ordered = true → ∀ i k, keep i → keep k → i < k → job i = job k →
    x i + p i ≤ x k
  separate : ∀ i k, keep i → keep k → i ≠ k → 0 < p i → 0 < p k →
    job i = job k ∨ mac i = mac k → x i + p i ≤ x k ∨ x k + p k ≤ x i

def prior (i : Fin N) : Finset (Fin N) :=
  univ.filter fun k => k < i ∧ job k = job i ∧ 0 < p k

def restore {α : Type} [AddMonoidWithOne α] (ordered : Bool)
    (x : Fin N → α) (i : Fin N) : α :=
  if 0 < p i then x i
  else if ordered then
    if h : (prior job p i).Nonempty then
      let k := (prior job p i).max' h
      x k + p k
    else 0
  else 0

variable {job mac p} {ordered : Bool} {x : Fin N → ℝ} {U : ℝ}

theorem keep_positive {i : Fin N} (hp : 0 < p i) :
    restore job p ordered x i = x i := if_pos hp

theorem restore_source (job p : Fin N → ℕ) (ordered : Bool) (x : Fin N → ℝ)
    (i : Fin N) :
    restore job p ordered x i + p i = 0 ∨
    ∃ k, k ≤ i ∧ job k = job i ∧ 0 < p k ∧ restore job p ordered x i + p i = x k + p k := by
  by_cases pos : 0 < p i
  · exact .inr ⟨i,le_rfl,rfl,pos,by rw [keep_positive pos]⟩
  have z := Nat.eq_zero_of_not_pos pos
  rw [restore,if_neg pos]
  cases ordered
  · simp [z]
  simp only [if_true]
  by_cases h : (prior job p i).Nonempty
  · rw [dif_pos h]
    obtain ⟨lt,eq,hp⟩ := (mem_filter.mp ((prior job p i).max'_mem h)).2
    exact .inr ⟨_,lt.le,eq,hp,by simp [z]⟩
  · simp [h,z]

theorem restore_valid (h : Valid job mac p ordered (fun i => 0 < p i) x U) :
    Valid job mac p ordered (fun _ => True) (restore job p ordered x) U := by
  have time (i : Fin N) : 0 ≤ restore job p ordered x i ∧ restore job p ordered x i + p i ≤ U := by
    by_cases pos : 0 < p i
    · rw [keep_positive pos]; exact h.times i pos
    have z := Nat.eq_zero_of_not_pos pos
    have src := restore_source job p ordered x i
    simp only [z,Nat.cast_zero,add_zero] at src ⊢
    rcases src with zero|⟨k,_,_,pk,eq⟩
    · rw [zero]; exact ⟨le_rfl,h.nonneg⟩
    · rw [eq]
      exact ⟨add_nonneg (h.times k pk).1 (Nat.cast_nonneg _),(h.times k pk).2⟩
  refine ⟨h.nonneg,fun i _ => time i,?_,?_⟩
  · intro ord i k _ _ lt eq
    rcases restore_source job p ordered x i with zero|⟨a,ai,aj,pa,src⟩
    · rw [zero]; exact (time k).1
    rw [src]
    have ak := ai.trans_lt lt
    have eq' := aj.trans eq
    by_cases pos : 0 < p k
    · rw [keep_positive pos]; exact h.order ord a k pa pos ak eq'
    have ma : a ∈ prior job p k := mem_filter.mpr ⟨mem_univ _,ak,eq',pa⟩
    have ne : (prior job p k).Nonempty := ⟨a,ma⟩
    rw [restore,if_neg pos,if_pos ord,dif_pos ne]
    obtain ⟨_,bj,pb⟩ := (mem_filter.mp ((prior job p k).max'_mem ne)).2
    rcases (le_max' _ _ ma).eq_or_lt with same|before
    · simp [same]
    · exact (h.order ord a _ pa pb before (eq'.trans bj.symm)).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · intro i k _ _ ne pi pk share
    rw [keep_positive pi,keep_positive pk]
    exact h.separate i k pi pk ne pi pk share

theorem delete_valid (h : Valid job mac p ordered (fun _ => True) x U) :
    Valid job mac p ordered (fun i => 0 < p i) x U :=
  ⟨h.nonneg, fun i _ => h.times i trivial,
   fun ord i k _ _ => h.order ord i k trivial trivial,
   fun i k _ _ => h.separate i k trivial trivial⟩

/-- Equality of attainable horizons, including the all-zero instance. -/
theorem observation1 (job mac p : Fin N → ℕ) (ordered : Bool) (U : ℝ) :
    (∃ x, Valid job mac p ordered (fun _ => True) x U) ↔
    ∃ x, Valid job mac p ordered (fun i => 0 < p i) x U := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨x,delete_valid h⟩
  · rintro ⟨x,h⟩; exact ⟨_,restore_valid h⟩

theorem restore_cast (job p : Fin N → ℕ) (ordered : Bool) (x : Fin N → ℕ) :
    (fun i => ((restore job p ordered x i : ℕ) : ℝ)) = restore job p ordered (fun i => (x i : ℝ)) := by
  funext i
  unfold restore
  split_ifs <;> simp

end Visits

namespace Shop
variable (s : Shop)

def Feasible (x : Fin s.N → ℝ) (U : ℝ) :=
  Visits.Valid s.job s.mac s.p true (fun _ => True) x U

theorem load_on_resource {x : Fin s.N → ℝ} (v : Finset s.Op) {U : ℝ}
    (hu : 0 ≤ U)
    (times : ∀ i ∈ v, 0 ≤ x i.val ∧ x i.val + s.p i.val ≤ U)
    (dis : ∀ i ∈ v, ∀ k ∈ v, i ≠ k →
      x i.val + s.p i.val ≤ x k.val ∨ x k.val + s.p k.val ≤ x i.val) :
    ((∑ i ∈ v, s.p i.val : ℕ) : ℝ) ≤ U := by
  induction v using Finset.strongInductionOn generalizing U with
  | _ v ih =>
    rcases v.eq_empty_or_nonempty with empty|ne
    · simpa [empty] using hu
    obtain ⟨k,hk,last⟩ := v.exists_max_image (fun i => x i.val) ne
    obtain ⟨sk,ck⟩ := times k hk
    have early (i : s.Op) (hi : i ∈ v.erase k) : 0 ≤ x i.val ∧ x i.val + s.p i.val ≤ x k.val := by
      obtain ⟨diff,mem⟩ := mem_erase.mp hi
      refine ⟨(times i mem).1,?_⟩
      rcases dis i mem k hk diff with before|after
      · exact before
      · have pk : (0:ℝ) < s.p k.val := by exact_mod_cast k.property
        exact False.elim (not_lt_of_ge (last i mem) ((lt_add_of_pos_right _ pk).trans_le after))
    have h := ih (v.erase k) (erase_ssubset hk) sk early
      (fun i hi j hj => dis i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
    rw [← sum_erase_add _ _ hk,Nat.cast_add]
    exact (add_le_add h le_rfl).trans ck

theorem lower {x U} (hx : s.Feasible x U) : (s.B : ℝ) ≤ U := by
  have le (v : Finset s.Op) (share : ∀ i ∈ v, ∀ k ∈ v,
      s.job i.val = s.job k.val ∨ s.mac i.val = s.mac k.val) :
      ((∑ i ∈ v, s.p i.val : ℕ) : ℝ) ≤ U :=
    s.load_on_resource v hx.nonneg (fun i _ => hx.times i.val trivial)
      (fun i hi k hk ne => hx.separate i.val k.val trivial trivial
        (fun eq => ne (Subtype.ext eq)) i.property k.property (share i hi k hk))
  have hn : (range s.n).Nonempty := ⟨0,mem_range.mpr s.hn⟩
  have hm : (range s.m).Nonempty := ⟨0,mem_range.mpr (by have := s.hm; omega)⟩
  obtain ⟨j,_,hj⟩ := (range s.n).exists_mem_eq_sup hn (fun j => ∑ i ∈ s.jobs j, s.p i.val)
  obtain ⟨a,_,ha⟩ := (range s.m).exists_mem_eq_sup hm (fun a => ∑ i ∈ s.machines a, s.p i.val)
  rw [B,hj,ha,Nat.cast_max]
  exact max_le
    (le _ (fun i hi k hk => .inl ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)))
    (le _ (fun i hi k hk => .inr ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)))

end Shop
end FinalT1

