import RunFlowOutput

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


variable {t : Op s → ℕ}

/-- One machine slot. Outer ranks and batch lengths are precomputed.
    Use a comparison/addition for each batch and at most twelve
    operations for a visit of another piece (test its batch, job,
    endpoints and short status, evaluate its slot and add). -/
def slotLoop (c : Colors t) (i : ℕ) (u : Op s) :=
  let q := frame t u
  let f := c.f q
  let n := slot f i u
  let earlier := ∑ r ∈ frames t, if rankOf s r < rankOf s q then cost s r else 0
  let localSum := ∑ w : Op s, if frame t w = q ∧ (v w).job < (v u).job then
        FlowShop.Whole.wt f i n w else 0
  (earlier + (lag s q n + localSum), 12 + 2*(frames t).card + 12*Fintype.card (Op s))

theorem slot_loop (c : Colors t) (i : ℕ) (u : Op s) :
    (slotLoop c i u).1 = actual c i u ∧ (slotLoop c i u).2 ≤ 12 + 14*(s.n*s.m) := by
  constructor
  · simp only [slotLoop,actual,queue,front,pool,sum_filter]
    congr 2
    apply sum_congr rfl
    intro w _
    by_cases e : frame t w = frame t u <;> simp only [e,true_and,if_true,if_false,false_and,ite_false,ite_true]
  · have := frames_le t
    have := op_count s
    simp only [slotLoop]
    omega

def filled (c : Colors t) (i j : ℕ) : ℕ × ℕ :=
  if h : i < s.m ∧ j < s.n ∧ 0 < s.p i j then
    slotLoop c i (address h.1 h.2.1 h.2.2) else (0,0)

theorem filled_spec (c : Colors t) (i j : ℕ) :
    (filled c i j).1 = put c i j ∧ (filled c i j).2 ≤ 12 + 14*(s.n*s.m) := by
  rw [filled,put]
  split
  · exact slot_loop _ _ _
  · exact ⟨rfl,Nat.zero_le _⟩

/-- Prefix maximum for zero visits. The first component is the value
    carried to the next index; the second records the last output.
    The activity test, addition and maximum cost at most three. -/
def restoreLoop (c : Colors t) (j : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | i+1 =>
    let a := restoreLoop c j i
    let u := filled c i j
    if 0 < s.p i j then (max a.1 (u.1+s.p i j),u.1,a.2.2+u.2+3)
    else (a.1,a.1,a.2.2+1)

theorem restore_loop (c : Colors t) (j i : ℕ) :
    (restoreLoop c j i).1 = FlowShop.Compose.past s.p (put c) j i ∧
    (restoreLoop c j i).2.2 ≤ i * (15+14*(s.n*s.m)) := by
  induction i with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ i ih =>
    have a := filled_spec c i j
    rw [restoreLoop,FlowShop.Compose.past,ih.1,a.1,Nat.succ_mul i]
    split <;> exact ⟨rfl,by dsimp;omega⟩

def answers (c : Colors t) (i j : ℕ) := (restoreLoop c j (i+1)).2.1

theorem answers_eq (c : Colors t) :
    answers c = FlowShop.Compose.restore s.p (put c) := by
  funext i j
  rw [answers,restoreLoop,FlowShop.Compose.restore,(filled_spec c i j).1,
    (restore_loop c j i).1]
  split <;> rfl

def writeCost (c : Colors t) := ∑ j ∈ range s.n, (restoreLoop c j s.m).2.2

theorem write_cost (c : Colors t) (hn : 0 < s.n) :
    writeCost c ≤ 29*(s.n*s.m)^2 := by
  apply le_trans (sum_le_sum (fun j _ => (restore_loop c j s.m).2))
  rw [sum_const,card_range,smul_eq_mul,←mul_assoc]
  have hm := Nat.mul_pos hn s.pos
  exact le_trans (Nat.mul_le_mul_left _
    (show 15+14*(s.n*s.m) ≤ 29*(s.n*s.m) by omega)) (le_of_eq (by ring))

end
end FlowShop.RunFlow

