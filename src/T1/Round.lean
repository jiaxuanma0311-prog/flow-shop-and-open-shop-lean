import T1.Base
namespace FinalT1.Shop
open Finset
variable (s : Shop)

theorem p_le (i : s.Op) : s.p i.val ≤ s.B := by
  apply le_trans _ (s.job_le (s.job i.val))
  exact single_le_sum (f := fun x : s.Op => s.p x.val) (fun _ _ => Nat.zero_le _) (by simp [jobs] : i ∈ s.jobs (s.job i.val))

theorem B_pos (i : s.Op) : 0 < s.B := i.property.trans_le (s.p_le i)

def entry (j a : ℕ) := ∑ i ∈ s.jobs j, if s.mac i.val = a then s.p i.val else 0
def h := ((range s.n).biUnion fun j => (range s.m).image (s.entry j)).card
def least (j : ℕ) := (range s.m).inf' (nonempty_range_iff.mpr (by have := s.hm; omega)) (s.entry j)
def longs (j : ℕ) := (range s.m).filter fun a => s.least j < s.entry j a
def r := (range s.n).sup fun j => (s.longs j).card
def ell := Nat.log 2 (s.m / (s.r+1))
def ordinary (p : ℕ) := Nat.clog 2 ((p*s.m + s.B - 1) / s.B)
def rounded (v : Bool) (p : ℕ) :=
  if v = true ∧ s.B < p*s.m then max (s.ordinary p) s.ell else s.ordinary p
def e (v : Bool) (i : s.Op) := s.rounded v (s.p i.val)
noncomputable def c (v : Bool) (i : s.Op) : ℝ :=
  ((s.p i.val:ℝ) * s.m)/((s.B:ℝ)*2^s.e v i)
def classes (v : Bool) := univ.image (s.e v)

theorem ordinary_iff {p t : ℕ} (hp : 0 < s.B) :
    s.ordinary p ≤ t ↔ p * s.m ≤ 2^t * s.B := by
  rw [ordinary, ← Nat.le_pow_iff_clog_le (by decide), Nat.div_le_iff_le_mul hp]
  omega

theorem ordinary_le (i : s.Op) : s.ordinary (s.p i.val) ≤ Nat.clog 2 s.m := by
  rw [s.ordinary_iff (s.B_pos i), Nat.mul_comm (s.p i.val)]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (s.p_le i)

theorem ell_le : s.ell ≤ Nat.clog 2 s.m := by
  by_cases h : s.m / (s.r + 1) = 0
  · simp [ell,h]
  apply Nat.le_of_not_gt
  intro gt
  have b := Nat.pow_lt_pow_right (by decide : 1 < 2) gt
  exact (not_lt.mpr (((Nat.pow_log_le_self 2 h).trans (Nat.div_le_self _ _)).trans
    (Nat.le_pow_clog (by decide) _))) b

theorem e_le (v : Bool) (i : s.Op) : s.e v i ≤ Nat.clog 2 s.m := by
  unfold e rounded
  split
  · exact max_le (s.ordinary_le i) s.ell_le
  · exact s.ordinary_le i

theorem ordinary_le_e (v : Bool) (i : s.Op) : s.ordinary (s.p i.val) ≤ s.e v i := by
  unfold e rounded
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem c_pos (v : Bool) (i : s.Op) : 0 < s.c v i := by
  have := s.B_pos i
  have := i.property
  have : 0 < s.m := lt_of_lt_of_le (by decide) s.hm
  unfold c
  positivity

theorem c_le (v : Bool) (i : s.Op) : s.c v i ≤ 1 := by
  have hp := s.B_pos i
  unfold c
  apply (div_le_one (by positivity)).2
  rw [mul_comm (s.B:ℝ)]
  exact_mod_cast (s.ordinary_iff hp).1 (s.ordinary_le_e v i)

theorem c_units (v : Bool) (i : s.Op) :
    (s.p i.val : ℝ) * s.m = s.B * (2:ℝ)^(s.e v i) * s.c v i := by
  have := s.B_pos i
  rw [c, mul_div_cancel₀ _ (by positivity)]

theorem scaled (v : Bool) (a : ℕ) :
    ∑ i ∈ s.machines a, (2:ℝ)^s.e v i * s.c v i ≤ (s.m:ℝ) := by
  by_cases empty : (s.machines a) = ∅
  · simp [empty]
  obtain ⟨i,_⟩ := nonempty_iff_ne_empty.mpr empty
  have := s.B_pos i
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s.B:ℝ))
  rw [mul_sum]
  simp_rw [← mul_assoc, ← s.c_units]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.mac_le a) (by positivity)

theorem classes_m (v : Bool) : (s.classes v).card ≤ Nat.clog 2 s.m + 1 := by
  apply le_trans _ (card_range _).le
  apply card_le_card
  intro t ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact mem_range.mpr (Nat.lt_succ_of_le (s.e_le v i))
end FinalT1.Shop

