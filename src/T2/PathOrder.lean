import T2.PathLengths
import T2.PathSize

namespace FinalT2.Path
open List
set_option exponentiation.threshold 1000

def Ordered (l r : ℕ) (xs : List ℕ) :=
  xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, l ≤ x ∧ x < r

theorem leaf_order (v : Node) (u : ℕ) : Ordered v.base v.edge (leaf v u) := by
  unfold leaf
  split
  · refine ⟨by simp,?_⟩
    intro x m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by positivity)) _⟩
  · simp [Ordered]

variable {P n : ℕ} {v x y : Node} {a b : ℕ} {ys : List Change}

theorem ordered_runs (h : Trail P n v a x ys b y) (p low : ℕ)
    (F : Call → List ℕ) (ok : ∀ q ∈ runs n p x low ys,
      Ordered q.node.base q.node.edge (F q)) :
    Ordered x.base y.edge ((runs n p x low ys).flatMap F) := by
  induction h generalizing low with
  | nil _ _ =>
    simp only [runs,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ok _ (by simp [runs])
  | @cons x a j z port rest b y ex l gap tail ih =>
    rw [runs] at ok ⊢
    rw [List.flatMap_cons]
    have head := ok _ (List.mem_cons.mpr (Or.inl rfl))
    have after := ih (cell P n j).lo (fun q m => ok q (List.mem_cons_of_mem _ m))
    have le : x.base ≤ z.base := (Nat.le_add_right _ _).trans gap
    have right : x.edge ≤ y.edge := gap.trans ((Nat.le_add_right _ _).trans tail.span)
    refine ⟨List.pairwise_append.mpr ⟨head.1,after.1,?_⟩,?_⟩
    · intro i hi k hk
      exact (head.2 i hi).2.trans_le (gap.trans (after.2 k hk).1)
    · intro i hi
      rcases List.mem_append.mp hi with h|h
      · exact ⟨(head.2 i h).1,(head.2 i h).2.trans_le right⟩
      · exact ⟨le.trans (after.2 i h).1,(after.2 i h).2⟩

theorem traverse_order (hp : 2 ≤ P) (port : PortMap) (k : ℕ) (v : Node) (u n : ℕ) :
    Ordered v.base v.edge (traverse P hp port k v u n) := by
  induction k generalizing v u n with
  | zero => exact leaf_order _ _
  | succ k ih =>
    rw [traverse]
    split
    · exact leaf_order _ _
    · rename_i go
      have tr := decode_trail hp u (capInput P v.zeros n) go
      have s := ordered_runs tr (decode P hp v u (capInput P v.zeros n)).finalPort 0
        (fun a => traverse P hp port k a.node (childSeed P port k u a.port) a.count)
        (fun _ _ => ih _ _ _)
      exact ⟨s.1,fun x hx => ⟨tr.bounds.2.1.range.1.trans (s.2 x hx).1,
        (s.2 x hx).2.trans_le tr.bounds.2.2.range.2.1⟩⟩

theorem raw_order (hp : 2 ≤ P) (port : PortMap) (s u : ℕ) :
    Ordered 0 (2^depth P) (raw P hp port s u) := by
  unfold raw
  split
  · simp [Ordered]
  · rename_i v e
    have fits := choose_range e
    have r := traverse_order hp port (blocks P) v (u/2^(P.log2+depth P)) (s/2)
    rw [Nat.zero_add] at fits
    exact ⟨r.1,fun x hx => ⟨Nat.zero_le x,(r.2 x hx).2.trans_le fits.2.1⟩⟩

theorem pad_contains {J s : ℕ} {xs : List ℕ} (h : Ordered 0 J xs) (bound : xs.length ≤ s) :
    xs.Sublist (pad J s xs) := by
  let all := List.range J
  let f := fun i => xs.contains i
  let used := all.filter f
  let extra := (all.filter (! f ·)).take (s-used.length)
  let ys := all.filter (fun i => f i || extra.contains i)
  have du : used.Nodup := (nodup_range).filter _
  have dy : ys.Nodup := (nodup_range).filter _
  have a : used ⊆ xs := fun _ m => contains_iff_mem.mp (mem_filter.mp m).2
  have b : ys ⊆ used ++ extra := by
    intro i m
    obtain ⟨i₁,i₂⟩ := mem_filter.mp m
    rw [mem_append]
    rcases Bool.or_eq_true _ _ |>.mp i₂ with l|r
    · exact Or.inl (mem_filter.mpr ⟨i₁,l⟩)
    · exact Or.inr (contains_iff_mem.mp r)
  have ul := (subperm_of_subset du a).length_le.trans bound
  have yl := (subperm_of_subset dy b).length_le
  rw [length_append] at yl
  have ex : extra.length ≤ s-used.length := by unfold extra;rw [length_take];exact min_le_left _ _
  have le : ys.length ≤ s := by omega
  change xs.Sublist (ys.take s)
  rw [take_of_length_le le]
  have c : xs ⊆ ys := by
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (h.2 i hi).2,
      (Bool.or_eq_true _ _).mpr (Or.inl (contains_iff_mem.mpr hi))⟩
  exact sublist_of_subperm_of_sorted (subperm_of_subset h.1.nodup c) h.1
    (List.pairwise_lt_range.filter _)

theorem padded_subsequence (hp : 2 ≤ P) (port : PortMap) (s : ℕ) (hs : 2 ≤ s)
    (u : Fin (2^seedBits P)) :
    (raw P hp port s u.val).Sublist (generated P hp port s u) :=
  pad_contains (raw_order hp port _ _) (raw_length hp port _ _ hs)

#print axioms padded_subsequence
end FinalT2.Path

