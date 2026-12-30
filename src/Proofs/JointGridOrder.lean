import JointFees
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset
noncomputable section
variable {J T : ℕ} (x : Word → Fin J) (H : Policy T) (s : ℝ)

theorem uniformBuilt (d : ℕ) (w : Word) (S : Finset (Clock T)) :
    Built (product s) (grid x d w S) (fun _ => 0) := by
  induction d generalizing w with
  | zero => exact leaf _ _ _ _
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact Or.inl (by simp [grid])
    simpa using join false (ih (w++[false])) (ih (w++[true])) ne (by simp)

theorem nestedBuilt (hn : Nested H) (d j : ℕ) (w : Word) (S : Finset (Clock T)) :
    Built (product s) (grid x d w S) (cost x H d j w S) := by
  induction d generalizing j w S with
  | zero => exact uniformBuilt x s 0 w S
  | succ d ih =>
    cases j with
    | zero => exact uniformBuilt x s (d+1) w S
    | succ j =>
      let B := block S (H (j+1))
      let a := w++[false]
      let b := w++[true]
      let m := fun i => grid x (d+1) w (B i)
      let f := fun i (p : Weights J T) =>
        cost x H d j a (B i) p + cost x H d (j+1) b (B i) p +
        fork (grid x d a (B i) p) (grid x d b (B i) p)
      have each (i) : Built (product s) (m i) (f i) := by
        rcases (B i).eq_empty_or_nonempty with h|ne
        · exact Or.inl (by intro p; simp [m,f,h,empty,grid,fork,FlowShop.Entropy.h])
        exact join true (ih j a (B i)) (ih (j+1) b (B i)) ne (fun _ => grid_fair _ _ _ _ _ _)
      have hm : grid x (d+1) w S = fun p => ∑ i, m i p :=
        funext fun _ => (grid_blocks _ _ _ _ _ _).symm
      have hf : cost x H (d+1) (j+1) w S = fun p => ∑ i, f i p := by
        funext p
        unfold f B
        rw [sum_add_distrib,sum_add_distrib,costs x H hn _ _ _ _ p (hn j),
          costs x H hn _ _ _ _ p (show Coarsens (H (j+1)) (H (j+1)) from ⟨id,rfl⟩)]
        rfl
      rw [hm,hf]
      exact total univ (product s) m f (fun i _ => each i)

def sumCost (j : ℕ) : ℕ → ℕ → Word → Weights J T → ℝ
  | d, 0, w, p => cost x H d j w univ p
  | 0, _+1, _, _ => 0
  | d+1, k+1, w, p => sumCost j d k (w++[false]) p + sumCost j d (k+1) (w++[true]) p

theorem startBuilt (hn : Nested H) (d j k : ℕ) (w : Word) :
    Built (product s) (grid x d w univ) (sumCost x H j d k w) := by
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact nestedBuilt _ _ _ hn 0 j _ _
    | succ k => exact leaf _ _ _ _
  | succ d ih =>
    cases k with
    | zero => exact nestedBuilt _ _ _ hn _ _ _ _
    | succ k =>
      have h := join false (ih k (w++[false])) (ih (k+1) (w++[true])) univ_nonempty (by simp)
      simp only [Bool.false_eq_true,if_false,add_zero] at h
      exact h
end
end FlowShop.CurrentPaths.Joint.Orders
