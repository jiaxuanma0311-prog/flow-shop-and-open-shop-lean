import RunFlowTie

/-! Deterministic short-segment coloring. Process the sorted list from
    its tail. At equal loads the scan keeps the smaller color. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


def best (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let a := best u k
    if u (k+1) < u a then k+1 else a

theorem best_ok (u : ℕ → ℕ) (k : ℕ) :
    best u k ≤ k ∧ ∀ i ≤ k, u (best u k) ≤ u i := by
  induction k with
  | zero => simp [best]
  | succ k ih =>
    rw [best]
    constructor
    · split <;> omega
    intro i hi
    by_cases le : i ≤ k
    · have h := ih.2 i le
      split <;> omega
    · rw [show i=k+1 by omega]
      split <;> omega

def leftKey (o : Op s) := key (fun x => s.m - (v x).first) o

theorem earlier {o y : Op s} (h : leftKey o ≤ leftKey y) : (v y).first ≤ (v o).first := by
  by_contra! bad
  have a := (mem_support.mp (v y).left).1
  exact (not_lt_of_ge h) (key_lt (t:=fun x => s.m - (v x).first) (by dsimp;omega))

def recolor : List (Op s) → Op s → ℕ
  | [] => fun _ => 0
  | o :: xs =>
    let f := recolor xs
    let c := best (usage xs.toFinset v f (v o).first) (A s-1)
    fun x => if x = o then c else f x

theorem greedy_ok (w : ℕ) (xs : List (Op s)) (nd : xs.Nodup)
    (sorted : Increasing leftKey xs) (sh : ∀ o ∈ xs.toFinset, (v o).Short)
    (cap : ∀ i, ∑ o ∈ xs.toFinset, atMachine (v o) i ≤ w) :
    (∀ o ∈ xs.toFinset, recolor xs o < A s) ∧
    ∀ i c, usage xs.toFinset v (recolor xs) i c ≤ w / A s + L s := by
  induction xs with
  | nil => simp [usage]
  | cons o xs ih =>
    let a := xs.toFinset
    let b := insert o a
    have sub : a ⊆ b := subset_insert _ _
    have ho : o ∈ b := mem_insert_self _ _
    have notmem : o ∉ a := fun m => (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp m)
    rw [List.toFinset_cons] at sh cap ⊢
    have mx (y) (hy : y ∈ b) : (v y).first ≤ (v o).first := by
      rcases mem_insert.mp hy with rfl|mem
      · exact le_rfl
      · exact earlier ((List.pairwise_cons.mp sorted).1 y (List.mem_toFinset.mp mem))
    have low (i) : ∑ y ∈ a, atMachine (v y) i ≤ w :=
      le_trans (sum_le_sum_of_subset sub) (cap i)
    let f := recolor xs
    obtain ⟨hf,hc⟩ := ih (List.nodup_cons.mp nd).2 (List.pairwise_cons.mp sorted).2
      (fun x hx => sh x (sub hx)) low
    obtain ⟨d,ld,bd⟩ := lighter a v f (v o).first w (low _)
    let c := best (usage a v f (v o).first) (A s-1)
    have z := best_ok (usage a v f (v o).first) (A s-1)
    have lt : c < A s := lt_of_le_of_lt z.1 (by omega)
    have sm : usage a v f (v o).first c ≤ w / A s := (z.2 d (by omega)).trans bd
    let g (x : Op s) := if x = o then c else f x
    change (∀ o ∈ b, g o < A s) ∧ ∀ i d, usage b v g i d ≤ _
    constructor
    · intro y hy
      unfold g
      split
      · exact lt
      · exact hf _ ((mem_insert.mp hy).resolve_left (by assumption))
    clear d ld bd
    intro i d
    have eq : usage b v g i d =
        (if c = d then atMachine (v o) i else 0) + usage a v f i d := by
      unfold usage
      conv => lhs; unfold b; rw [sum_insert notmem]
      congr 1
      · simp [g]
      · apply sum_congr rfl
        intro y hy
        simp [g,show y ≠ o from fun e => notmem (e ▸ hy)]
    rw [eq]
    by_cases hit : c = d ∧ i ∈ (v o).machines
    · obtain ⟨rfl,hi⟩ := hit
      have pull : usage a v f i c ≤ usage a v f (v o).first c := by
        apply sum_le_sum
        intro y hy
        by_cases use : f y = c ∧ i ∈ (v y).machines
        · obtain ⟨he,hm⟩ := use
          have ht := (v y).interval.mpr
            ⟨mx y (sub hy),((v o).interval.mp hi).1.trans ((v y).interval.mp hm).2⟩
          simp only [he,ite_true,atMachine,if_pos hm,if_pos ht,← (v y).time hm,
            ← (v y).time ht,le_refl]
        · unfold atMachine
          split_ifs <;> simp_all only [not_and,le_refl,Nat.zero_le] <;> tauto
      have len : (v o).duration ≤ L s := ((v o).fits (sh o ho)).2.2
      rw [if_pos rfl,atMachine,if_pos hi,← (v o).time hi,add_comm]
      exact Nat.add_le_add (pull.trans sm) len
    · have z : (if c = d then atMachine (v o) i else 0) = 0 := by
        unfold atMachine
        split_ifs <;> tauto
      rw [z,zero_add]
      exact hc i d


end
end FlowShop.RunFlow

