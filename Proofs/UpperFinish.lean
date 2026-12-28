import UpperActual
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace CurrentUpper
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]

def groupAt (u : Blocks I C) (x : ℕ → I → ℤ) (a : ℕ) (z : ℤ) : Finset I :=
  univ.filter fun i => x a i / 2^a = z ∧ u.e i = a

def listed (u : Blocks I C) (x : ℕ → I → ℤ) (a : ℕ) (z : ℤ) (v : I → Interval) :=
  (groupAt u x a z).toList.map v

omit [Fintype I] [DecidableEq I] [DecidableEq C] in
theorem list_work (xs : List I) (v : I → Interval) (m : ℕ) :
    work (xs.map v) m =
      (xs.map fun i => if hits (v i) m then (v i).p else 0).sum := by
  induction xs <;> simp_all [work]

omit [DecidableEq I] [DecidableEq C] in
theorem real_work {u : Blocks I C} {x : ℕ → I → ℤ} {a : ℕ} {z : ℤ}
    {v : I → Interval} {B k : ℕ} (pos : 0 < k)
    (cover : ∀ i m, hits (v i) m ↔ m ∈ u.machines i)
    (units : ∀ i, ((v i).p : ℝ)*k = (B:ℝ)*2^(u.e i)*u.c i)
    (m : ℕ)
    (massBound : (∑ i, if x a i / 2^a = z then
        (if m ∈ u.machines i ∧ u.e i = a then u.c i else 0) else 0) ≤ 7129) :
    work (listed u x a z v) m ≤ (7129*B*2^a)/k := by
  unfold listed
  rw [list_work,sum_map_toList,groupAt,sum_filter]
  apply (Nat.le_div_iff_mul_le pos).2
  have h : (∑ i, if x a i / 2^a = z ∧ u.e i = a then
      (if hits (v i) m then ((v i).p:ℝ) else 0) else 0) * k ≤ 7129*(B:ℝ)*2^a := by
    have w := mul_le_mul_of_nonneg_left massBound (by positivity : 0 ≤ (B:ℝ)*2^a)
    rw [mul_sum] at w
    rw [sum_mul,show (7129:ℝ)*B*2^a = B*2^a*7129 by ring]
    apply le_trans _ w
    apply sum_le_sum
    intro i _
    simp only [cover i m]
    by_cases key : x a i / 2^a = z
    · by_cases he : u.e i = a
      · by_cases mem : m ∈ u.machines i
        · simpa [key,mem,he] using le_of_eq (units i)
        · simp [key,mem]
      · simp [key,he]
    · simp [key]
  exact_mod_cast h

def budget (B k A L a : ℕ) := (7129*B*2^a)/k + (A-1)*L

theorem budget_total {B k A L a : ℕ} (pos : 0 < k) (short : k*((A-1)*L) ≤ B)
    (zs : Finset ℕ) (size : 2^a ≤ 2*k)
    (keys : ∀ z ∈ zs, z*2^a < 172*k) : zs.card * budget B k A L a ≤ 1240620*B := by
  have card := label_count zs (by positivity : 0 < 2^a) size keys
  have rate : budget B k A L a * k ≤ 7130*B*2^a := by
    unfold budget
    rw [Nat.add_mul, Nat.mul_comm ((A-1)*L)]
    have b : B ≤ B*2^a := Nat.le_mul_of_pos_right _ (by positivity)
    have h := Nat.div_mul_le_self (7129*B*2^a) k
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = zs.card * (budget B k A L a * k) := by ring
    _ ≤ zs.card * (7130 * B * 2^a) := Nat.mul_le_mul_left _ rate
    _ = (zs.card * 2^a) * (7130*B) := by ring
    _ ≤ (174*k) * (7130*B) := Nat.mul_le_mul_right _ card
    _ = _ := by ring

/-- The actual dyadic construction and the integer earliest-start schedule
    use the same run of signs and the same group membership. -/
theorem scheduled_run [Fintype C] (li : Balancer)
    {u : Blocks I C} {q B k A L : ℕ} (p : Partition u q)
    (x₀ : I → ℤ) (nonneg : ∀ i, 0 ≤ u.c i)
    (total : ∀ m, (∑ i, if m ∈ u.machines i then (2:ℝ)^(u.e i) * u.c i else 0) ≤ 2^q)
    (v : I → Interval) (pos : 0 < k)
    (cover : ∀ i m, hits (v i) m ↔ m ∈ u.machines i)
    (units : ∀ i, ((v i).p : ℝ)*k = (B:ℝ)*2^(u.e i)*u.c i)
    (cap : ∀ i, Limit A L (v i)) :
    ∃ (x : ℕ → I → ℤ) (s : ℕ → C → Bool), x q = x₀ ∧ Run q (actual u) x s ∧
    ∀ a ≤ q, ∀ (z : ℤ) (later older : List Interval) (b : Interval),
      ordered (listed u x a z v) = later ++ b :: older →
      ∀ m, hits b m →
        start (clock older) b m + b.p ≤ budget B k A L a ∧
        (m < b.hi → start (clock older) b m + b.p ≤ start (clock older) b (m+1)) ∧
        (∀ y tail between, older = between ++ y::tail → hits y m →
          start (clock tail) y m + y.p ≤ start (clock older) b m) := by
  obtain ⟨x,s,h,run,bound⟩ := all_machines li p x₀ nonneg total
  refine ⟨x,s,h,run,?_⟩
  intro a ha z later older b hb m hm
  have cap' : ∀ t ∈ listed u x a z v, Limit A L t := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact cap i
  exact batch_schedule _ cap'
    (fun i => real_work pos cover units i (bound i a ha z)) later older b hb m hm

end
end CurrentUpper
