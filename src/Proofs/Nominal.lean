import Segments

/-! Extraction of the dyadic nominal duration and of the coefficients
    required by the vector-balancing lemma. -/
namespace FlowShop.Compression
open Finset FlowShop.Batching
noncomputable section

variable {s : Shop} {x z i j : ℕ}

theorem exists_scale (x u : ℕ) : ∃ d : ℕ, x ≤ 2^d * max u 1 :=
  ⟨x, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

def exponent (x u : ℕ) := Nat.find (exists_scale x u)

theorem rounded {x u : ℕ} (hu : 0 < u) : x ≤ 2^(exponent x u)*u := by
  simpa [exponent,max_eq_left (show 1 ≤ u from hu)] using Nat.find_spec (exists_scale x u)

theorem minimal {x u d : ℕ} (h : x ≤ 2^d * u) : exponent x u ≤ d :=
  Nat.find_min' (exists_scale x u) (h.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))

theorem budget (x u : ℕ) : 2^(exponent x u)*u ≤ u + 2*x := by
  cases eq : exponent x u with
  | zero => simp
  | succ k =>
    have less : 2^k*u < x := lt_of_not_ge fun h => by
      have t := minimal h
      omega
    rw [pow_succ, Nat.mul_right_comm]
    omega

def D (s : Shop) := 2^exponent (5*K s) 1
def roundExp (s : Shop) (x : ℕ) := exponent (x*s.m) (A s*B s)
def times (s : Shop) := (range s.n).biUnion
  (fun j => (active s j).image (fun i => s.p i j))

theorem D_limits (s : Shop) : 5*K s ≤ D s ∧ D s < 10*K s := by
  let y := 5*K s
  have p := (bounds s).1
  have h : y ≤ 2^exponent y 1 := by
    simpa only [Nat.mul_one] using (rounded (x:=y) (show 0 < 1 by decide))
  change y ≤ 2^exponent y 1 ∧ 2^exponent y 1 < _
  refine ⟨h,?_⟩
  cases eq : exponent y 1 with
  | zero => simp; omega
  | succ k =>
    have less : 2^k < y := lt_of_not_ge fun t => by
      have a := minimal (u:=1) (by simpa using t : y ≤ 2^k * 1)
      omega
    rw [pow_succ]
    unfold y at less
    omega

theorem time_le (h : x ∈ times s) : x ≤ B s := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact entry_bound (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp hj)

namespace Part
variable (o : Part s)

def nominal := 2^roundExp s o.duration
theorem source : o.duration ∈ times s := by
  apply mem_biUnion.mpr
  exact ⟨o.job,mem_range.mpr o.ok,mem_image_of_mem _ (mem_filter.mp o.left).1⟩

include o in
theorem posB : 0 < B s := o.positive.trans_le o.bound
include o in
theorem posA : 0 < A s * B s := Nat.mul_pos (bounds s).2.2.1 o.posB
theorem posN : 0 < o.nominal := Nat.pow_pos (by decide)

theorem upper : o.duration * s.m ≤ o.nominal * (A s * B s) :=
  rounded o.posA

theorem unit (h : o.Short) : o.nominal = 1 := by
  have hu : o.duration*s.m ≤ 2^0*(A s * B s) := by
    rw [show o.duration = least s o.job from h,Nat.mul_comm,pow_zero,one_mul]
    exact (least_load o.ok).trans (Nat.le_mul_of_pos_left _ (bounds s).2.2.1)
  have e := Nat.eq_zero_of_le_zero (minimal hu)
  rw [nominal,roundExp,e,pow_zero]

theorem divides : o.nominal ∣ D s := by
  apply pow_dvd_pow
  have lo := (D_limits s).1
  apply minimal
  calc
    _ ≤ B s * (K s * A s) := Nat.mul_le_mul o.bound (bounds s).2.2.2.1
    _ = K s * (A s * B s) := by ac_rfl
    _ ≤ D s * (A s * B s) := Nat.mul_le_mul_right _ (by omega)

end Part

def nom (s : Shop) (j z : ℕ) :=
  if h : z ∈ keys s j then 2 ^ roundExp s (s.p ((support s j z).min' (runs h)) j) else 1

theorem nominal_eq (o : Part s) : nom s o.job o.key = o.nominal := by
  rw [nom,dif_pos o.valid]
  rfl

theorem fiber_sum (s : Shop) (j : ℕ) (f : ℕ → ℕ) :
    ∑ z ∈ keys s j, ∑ i ∈ support s j z, f i = ∑ i ∈ active s j, f i :=
  sum_fiberwise_of_maps_to (g:=owner s j) (fun _ h => mem_image_of_mem _ h) f

theorem path_time (s : Shop) (j : ℕ) :
    ∑ z ∈ keys s j, ∑ i ∈ support s j z, s.p i j = ∑ i ∈ range s.m, s.p i j := by
  rw [fiber_sum s j (fun i => s.p i j)]
  unfold active
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by split <;> omega

theorem path_load (hj : j < s.n) : ∑ z ∈ keys s j, nom s j z ≤ 5*K s := by
  by_cases empty : keys s j = ∅
  · simp [empty]
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
  have hp := (part hj hk).posA
  have one (z) (hz : z ∈ keys s j) : nom s j z * (A s * B s) ≤
      A s * B s + 2 * ((∑ i ∈ support s j z, s.p i j)*s.m) := by
    let o := part hj hz
    have e : nom s j z = o.nominal := nominal_eq o
    have h : o.duration ≤ ∑ i ∈ support s j z, s.p i j :=
      single_le_sum (f:=fun i => s.p i j) (fun _ _ => Nat.zero_le _) o.left
    rw [e]
    exact (budget (o.duration*s.m) (A s*B s)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h)) _)
  have q := sum_le_sum one
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← sum_mul,path_time] at q
  have low := key_count hj
  have count : (keys s j).card ≤ 3 * K s := by unfold K at *; omega
  have mLoad : (∑ i ∈ range s.m, s.p i j) * s.m ≤ K s * (A s * B s) := by
    exact (Nat.mul_le_mul (job_bound hj) (bounds s).2.2.2.1).trans_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_right _ hp
  exact q.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ count)
    (Nat.mul_le_mul_left _ mLoad)).trans_eq (by ring))

theorem path_bound (hj : j < s.n) : ∑ z ∈ keys s j, nom s j z ≤ D s :=
  (path_load hj).trans (D_limits s).1

end
end FlowShop.Compression
