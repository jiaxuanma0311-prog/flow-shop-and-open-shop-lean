import UpperFinish
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace CurrentUpper
open Finset
noncomputable section

abbrev Slot := Σ _ : ℕ, ℕ
def mark (t : Slot) := t.2 * 2^t.1
def precedes (s t : Slot) : Prop :=
  mark s < mark t ∨ (mark s = mark t ∧ s.1 < t.1)
instance (s t : Slot) : Decidable (precedes s t) := by unfold precedes; infer_instance

theorem before_trans {s t u : Slot} (h : precedes s t) (g : precedes t u) :
    precedes s u := by unfold precedes at *; omega

theorem slot_cases (s t : Slot) : precedes s t ∨ s = t ∨ precedes t s := by
  by_cases a : s.1 = t.1 ∧ mark s = mark t
  · right; left
    rcases s with ⟨k,u⟩
    rcases t with ⟨l,w⟩
    simp only [mark] at a
    obtain ⟨rfl,b⟩ := a
    have e := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^k) b
    rw [e]
  · unfold precedes; omega

def offset (slots : Finset Slot) (time : Slot → ℕ) (s : Slot) :=
  ∑ b ∈ slots, if precedes b s then time b else 0

theorem add_slot {slots : Finset Slot} (time : Slot → ℕ) {s : Slot} (hs : s ∈ slots) :
    offset slots time s + time s =
      ∑ b ∈ slots, if precedes b s ∨ b = s then time b else 0 := by
  have one : time s = ∑ b ∈ slots, if b = s then time b else 0 := by
    simp [hs]
  unfold offset
  conv_lhs => rhs; rw [one]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = s
  · subst i; simp [precedes]
  · simp [h]

theorem offset_bound {slots : Finset Slot} (time : Slot → ℕ) {s : Slot} (hs : s ∈ slots) :
    offset slots time s + time s ≤ ∑ b ∈ slots, time b := by
  rw [add_slot time hs]
  apply sum_le_sum
  intro i _
  split <;> omega

theorem offset_step {slots : Finset Slot} (time : Slot → ℕ) {s t : Slot} (hs : s ∈ slots)
    (ord : precedes s t) : offset slots time s + time s ≤ offset slots time t := by
  rw [add_slot time hs]
  apply sum_le_sum
  intro i _
  split
  next h =>
    have : precedes i t := h.elim (fun u => before_trans u ord) (fun e => e.symm ▸ ord)
    simp [this]
  next => exact Nat.zero_le _

def indices (k a : ℕ) := (range (172*k / 2^a+1)).filter fun z => z * 2^a < 172*k
def calendar (e : Finset ℕ) (k : ℕ) : Finset Slot := e.sigma (indices k)
def lengthOf (B k A L : ℕ) (s : Slot) := budget B k A L s.1

theorem calendar_cost {B k A L : ℕ} (pos : 0 < k) (short : k*((A-1)*L) ≤ B)
    (e : Finset ℕ) (small : ∀ a ∈ e, 2^a ≤ 2*k) :
    (∑ b ∈ calendar e k, lengthOf B k A L b) ≤ e.card * (1240620 * B) := by
  unfold calendar
  rw [sum_sigma]
  calc
    _ ≤ ∑ _ ∈ e, 1240620*B := by
      apply sum_le_sum
      intro a ha
      simp only [lengthOf,sum_const,smul_eq_mul]
      exact budget_total pos short _ (small a ha) (fun _ h => (mem_filter.mp h).2)
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem calendar_mem {e : Finset ℕ} {k : ℕ} {b : Slot} (h : b.1 ∈ e)
    (small : mark b < 172*k) : b ∈ calendar e k := by
  apply mem_sigma.mpr
  refine ⟨h,mem_filter.mpr ⟨mem_range.mpr ?_, small⟩⟩
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.le_of_lt small))

theorem compare_tails {u v : Interval} (non : u.job ≠ v.job)
    {a b t w : List Interval} (h : a ++ u::t = b ++ v::w) :
    (∃ l, t = l ++ v::w) ∨ (∃ l, w = l ++ u::t) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact False.elim (non (congrArg Interval.job (List.cons.inj h).1))
    | cons x xs => exact Or.inl ⟨xs,(List.cons.inj h).2⟩
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr ⟨xs,(List.cons.inj h).2.symm⟩
    | cons y ys => exact ih (List.cons.inj h).2

theorem same_machine {u v : Interval} {i : ℕ} (non : u.job ≠ v.job)
    (hu : hits u i) (hv : hits v i) {a b t w : List Interval}
    (h : a ++ u::t = b ++ v::w) :
    start (clock t) u i + u.p ≤ start (clock w) v i ∨
    start (clock w) v i + v.p ≤ start (clock t) u i := by
  rcases compare_tails non h with ⟨l,rfl⟩ | ⟨l,rfl⟩
  · exact Or.inr (finishes_before_later v u l w i hv)
  · exact Or.inl (finishes_before_later u v l t i hu)

theorem later_machine (f : ℕ → ℕ) (u : Interval) {i j : ℕ}
    (h : hits u i) (lt : i < j) : start f u i + u.p ≤ start f u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst j; exact job_ready f u _ h.1
    · have g := ih (by omega)
      have h' := job_ready f u j (le_trans h.1 (by omega))
      omega

end
end CurrentUpper
