import T1.Base
import T1.Positions
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Max

namespace FinalT1.Shop
open Finset
noncomputable section
variable (s : Shop) (e : s.Op → ℕ)
def before (i : s.Op) := univ.filter fun t : s.Op =>
  s.job t.val = s.job i.val ∧ t.val < i.val
def w (j : ℕ) (i : s.Op) := atScale (e i) j
def pre (j : ℕ) (i : s.Op) := ∑ t ∈ s.before i, s.w e j t
def k (j : ℕ) (i : s.Op) := ⌊s.pre e j i + s.w e j i⌋₊
def block (j : ℕ) (i : s.Op) := (s.job i.val, s.k e j i)
def initial (i : s.Op) := ∑ j ∈ range s.q, 3 * 2^j * s.k e j i

theorem w_bound (j : ℕ) (i : s.Op) : 0 ≤ s.w e j i ∧ s.w e j i ≤ 1 := by
  unfold w atScale
  split
  · exact ⟨by unfold chargeWeight; positivity,weight_cap _⟩
  · exact ⟨le_rfl,by norm_num⟩

theorem pre_pos (j : ℕ) (i : s.Op) : 0 ≤ s.pre e j i :=
  sum_nonneg fun u _ => (s.w_bound e j u).1

theorem k_step (j : ℕ) (i : s.Op) :
    s.k e j i = ⌊s.pre e j i⌋₊ + if (⌊s.pre e j i⌋₊:ℝ) + 1 ≤ s.pre e j i + s.w e j i then 1 else 0 := by
  have a := Nat.floor_le (s.pre_pos e j i)
  have b := Nat.lt_floor_add_one (s.pre e j i)
  have c := s.w_bound e j i
  have d : (s.k e j i : ℝ) ≤ s.pre e j i + s.w e j i := Nat.floor_le (add_nonneg (s.pre_pos e j i) c.1)
  have h : s.pre e j i + s.w e j i < (s.k e j i : ℝ) + 1 := Nat.lt_floor_add_one _
  split
  · have hi : s.k e j i < ⌊s.pre e j i⌋₊ + 2 := by exact_mod_cast (show (s.k e j i : ℝ) < (⌊s.pre e j i⌋₊:ℝ) + 2 by linarith [c.2])
    have lo : ⌊s.pre e j i⌋₊ < s.k e j i := by exact_mod_cast (show (⌊s.pre e j i⌋₊:ℝ) < (s.k e j i : ℝ) by linarith)
    omega
  · have hi : s.k e j i < ⌊s.pre e j i⌋₊ + 1 := by exact_mod_cast (show (s.k e j i : ℝ) < (⌊s.pre e j i⌋₊:ℝ) + 1 by linarith)
    have lo : ⌊s.pre e j i⌋₊ ≤ s.k e j i := Nat.floor_mono (le_add_of_nonneg_right c.1)
    omega

theorem upto (j : ℕ) (i : s.Op) :
    ∑ t ∈ insert i (s.before i), s.w e j t = s.pre e j i + s.w e j i := by
  rw [sum_insert (by simp [before]),add_comm]; rfl

theorem before_sum (j : ℕ) {i t : s.Op} (same : s.job i.val = s.job t.val) (lt : i.val < t.val) :
    s.pre e j i + s.w e j i ≤ s.pre e j t := by
  rw [← s.upto]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => (s.w_bound e j a).1)
  intro a h
  rcases mem_insert.mp h with rfl|p
  · exact mem_filter.mpr ⟨mem_univ _,same,lt⟩
  · obtain ⟨u,v⟩ := (mem_filter.mp p).2
    exact mem_filter.mpr ⟨mem_univ _,u.trans same,v.trans lt⟩

theorem ordered (j : ℕ) {i t : s.Op} (same : s.job i.val = s.job t.val)
    (lt : i.val < t.val) : s.k e j i ≤ s.k e j t :=
  Nat.floor_mono ((s.before_sum e j same lt).trans (le_add_of_nonneg_right (s.w_bound e j t).1))

theorem rises {i t : s.Op} (same : s.job i.val = s.job t.val) (lt : i.val < t.val) :
    s.k e (e t) i < s.k e (e t) t := by
  have a : s.k e (e t) i ≤ ⌊s.pre e (e t) t⌋₊ := Nat.floor_mono (s.before_sum e (e t) same lt)
  have b : s.w e (e t) t = 1 := by simp [w, atScale, chargeWeight]
  rw [s.k_step e (e t) t,b,if_pos (by linarith [Nat.floor_le (s.pre_pos e (e t) t)])]
  omega

theorem budget (j : ℕ) (b : ℕ × ℕ) :
    (∑ i, if s.block e j i = b then s.w e j i else 0) < 2 := by
  rw [← sum_filter]
  let A := univ.filter (fun i => s.block e j i = b)
  change (∑ i ∈ A, s.w e j i) < 2
  by_cases n : A.Nonempty
  · obtain ⟨l,hl,mn⟩ := exists_min_image A (fun i => i.val) n
    obtain ⟨r,hr,mx⟩ := exists_max_image A (fun i => i.val) n
    have same (t : s.Op) (ht : t ∈ A) : s.block e j t = s.block e j r :=
      (mem_filter.mp ht).2.trans (mem_filter.mp hr).2.symm
    have job (t : s.Op) (ht : t ∈ A) : s.job t.val = s.job r.val := congrArg Prod.fst (same t ht)
    have key : s.k e j l = s.k e j r := congrArg Prod.snd (same l hl)
    have sub : s.before l ∪ A ⊆ insert r (s.before r) := by
      intro t ht
      rcases mem_union.mp ht with p|p
      · obtain ⟨u,v⟩ := (mem_filter.mp p).2
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,u.trans (job l hl),v.trans_le (mn r hr)⟩)
      · rcases (mx t p).eq_or_lt with eq|q
        · exact mem_insert.mpr (Or.inl (Subtype.ext eq))
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,job t p,q⟩)
    have dis : Disjoint (s.before l) A :=
      disjoint_left.mpr fun t p q => (not_lt_of_ge (mn t q)) (mem_filter.mp p).2.2
    have h := sum_le_sum_of_subset_of_nonneg (f:=s.w e j) sub (fun t _ _ => (s.w_bound e j t).1)
    rw [sum_union dis,s.upto] at h
    change s.pre e j l + _ ≤ _ at h
    have lo : (s.k e j l:ℝ) ≤ s.pre e j l + s.w e j l := Nat.floor_le (add_nonneg (s.pre_pos e j l) (s.w_bound e j l).1)
    have hi : s.pre e j r + s.w e j r < (s.k e j r:ℝ)+1 := Nat.lt_floor_add_one _
    rw [key] at lo
    linarith [(s.w_bound e j l).2]
  · simp [not_nonempty_iff_eq_empty.mp n]

end
end FinalT1.Shop

