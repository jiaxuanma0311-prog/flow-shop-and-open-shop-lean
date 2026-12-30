import WholeQueue
import WholePool

namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {s : Shop} {t : Op s → ℕ} {q : Frame}
def short (t : Op s → ℕ) (q : Frame) := (pool t q).filter (fun o => (v o).Short)
def step (s : Shop) := W s C / A s + L s
def cost (s : Shop) (q : Frame) := span s q.1 + (2*A s-1)*step s

theorem choose_colors (h : (build s).Certificate t) (q : Frame) :
    ∃ f : Op s → ℕ, (∀ o ∈ short t q, f o < A s) ∧
      ∀ i c, usage (short t q) v f i c ≤ step s := by
  apply colored v (W s C) (short t q) (fun _ ho => (mem_filter.mp ho).2)
  intro i
  rcases (short t q).eq_empty_or_nonempty with e|⟨o,ho⟩
  · simp [e]
  obtain ⟨m,d⟩ := mem_filter.mp ho
  have eq : (build s).expn o = q.1 := congrArg Prod.fst (mem_filter.mp m).2
  have a := (v o).unit d
  rw [nominal,eq] at a
  have b := frame_load h q i
  rw [span,a,one_mul] at b
  exact le_trans (sum_le_sum_of_subset (filter_subset _ _)) b

def slot (f : Op s → ℕ) (i : ℕ) (o : Op s) :=
  if (v o).Short then i % A s + f o + 1 else 0
def lag (s : Shop) (q : Frame) (n : ℕ) :=
  if n = 0 then 0 else span s q.1 + (n-1)*step s
def len (s : Shop) (q : Frame) (n : ℕ) := if n = 0 then span s q.1 else step s
def wt (f : Op s → ℕ) (i n : ℕ) (o : Op s) :=
  if slot f i o = n then atMachine (v o) i else 0

theorem slot_cost (h : (build s).Certificate t) {f : Op s → ℕ}
    (cap : ∀ i c, usage (short t q) v f i c ≤ step s) (i n : ℕ) :
    ∑ o ∈ pool t q, wt f i n o ≤ len s q n := by
  by_cases z : n = 0
  · rw [len,if_pos z]
    apply le_trans _ (frame_load h q i)
    apply sum_le_sum
    intro o _
    unfold wt
    split <;> simp
  rw [len,if_neg z]
  apply le_trans _ (cap i (n-1-i%A s))
  rw [usage,short,sum_filter]
  apply sum_le_sum
  intro o _
  unfold wt slot
  split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega

def queue (t : Op s → ℕ) (q : Frame) (f : Op s → ℕ) (i : ℕ) (o : Op s) :=
  lag s q (slot f i o) +
    front (pool t q) (fun x => (v x).job) (wt f i (slot f i o)) o

theorem finishes (h : (build s).Certificate t) {f : Op s → ℕ}
    (cap : ∀ i c, usage (short t q) v f i c ≤ step s)
    {o : Op s} (mem : o ∈ pool t q) {i : ℕ} (hi : i ∈ (v o).machines) :
    queue t q f i o + (v o).duration ≤ lag s q (slot f i o) + len s q (slot f i o) := by
  rw [queue,add_assoc]
  apply Nat.add_le_add_left
  have u := (front_total mem (fun x => (v x).job) (wt f i (slot f i o))).trans
    (slot_cost h cap i (slot f i o))
  rwa [show wt f i (slot f i o) o = (v o).duration by
    rw [wt,if_pos rfl,atMachine,if_pos hi,(v o).time hi]] at u

theorem lag_lt (s : Shop) (q : Frame) {x y : ℕ} (lt : x < y) :
    lag s q x + len s q x ≤ lag s q y := by
  have a := Nat.mul_le_mul_right (step s) (show x ≤ y-1 by omega)
  have b := Nat.succ_mul (x-1) (step s)
  by_cases hx : x = 0
  · simp [hx,lag,len,show y ≠ 0 by omega]
  rw [show (x-1).succ = x by omega] at b
  unfold lag len
  split_ifs <;> omega

end
end FlowShop.Whole

