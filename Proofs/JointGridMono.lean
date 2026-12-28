import JointGridReads
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset Records
noncomputable section
variable {J T D : ℕ} {p : Weights J T} {f g : Policy T}

theorem grid_nn (x : Word → Fin J) (d : ℕ) (w : Word) (S : Finset (Clock T))
    (hp : ∀ y, 0 ≤ p y) : 0 ≤ grid x d w S p := by
  unfold grid
  apply mul_nonneg (by positivity)
  exact sum_nonneg fun i _ => mul_nonneg ((uniform d w).nn i) (sum_nonneg fun t _ => hp _)

theorem less_info (x : Word → Fin J) (d : ℕ) (w : Word) (S : Finset (Clock T))
    (hp : ∀ y, 0 ≤ p y) {h k : Bin T} (le : Coarsens h k) :
    one x d w h S p ≤ one x d w k S p := by
  rw [← one_blocks x d w le S p]
  apply sum_le_sum
  intro i _
  rw [← grid_blocks _ _ _ _ _ k,← grid_blocks x d (w++[true]) _ _ k]
  exact fork_convex _ _ (fun _ => grid_nn _ _ _ _ hp) (fun _ => grid_nn _ _ _ _ hp)

theorem less_cost (x : Word → Fin J) (d j : ℕ) (w : Word) (S : Finset (Clock T))
    (hp : ∀ y, 0 ≤ p y) (le : ∀ i, Coarsens (g i) (f i)) :
    cost x g d j w S p ≤ cost x f d j w S p := by
  induction d generalizing w j with
  | zero => exact le_rfl
  | succ d ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [cost,cost]
      exact add_le_add (add_le_add (ih _ _) (ih _ _)) (less_info _ _ _ _ hp (le _))

theorem less_all (x : Word → Fin J) (d j k : ℕ) (w : Word)
    (hp : ∀ y, 0 ≤ p y) (le : ∀ i, Coarsens (g i) (f i)) :
    sumCost x g j d k w p ≤ sumCost x f j d k w p := by
  induction d generalizing w k with
  | zero =>
    cases k with
    | zero => exact less_cost _ _ _ _ _ hp le
    | succ k => exact le_rfl
  | succ d ih =>
    cases k with
    | zero => exact less_cost _ _ _ _ _ hp le
    | succ k => exact add_le_add (ih _ _) (ih _ _)

structure Order (s : ℝ) (H : Policy T) (j k : ℕ) (D : ℕ) where
  tree : Reveal (Cell (2^D) T)
  complete : Reveal.full tree
  ok : Reveal.fair (product s) tree
  formula : ∀ p, Reveal.charge p tree = sumCost (index D) H j D k [] p

def order (D : ℕ) (s : ℝ) (H : Policy T) (j k : ℕ) (hn : Nested H) : Order s H j k D := by
  have build := startBuilt (index D) H s hn D j k []
  have ex := build.resolve_left (fun z => (grid_pos (index D) D [] univ_nonempty).ne' (z _).1)
  let t := Classical.choose ex
  obtain ⟨ok,eq⟩ := Classical.choose_spec ex
  exact ⟨t,fun p => (eq p).1.trans (entire _ _),ok,fun p => (eq p).2⟩

theorem Order.more {s : ℝ} {j k : ℕ} (a : Order s f j k D) (b : Order s g j k D)
    (le : ∀ i, Coarsens (g i) (f i)) : Reveal.Refines a.tree b.tree := by
  refine .ordered _ _ (fun p => (a.complete p).trans (b.complete p).symm) ?_
  intro p hp
  rw [a.formula,b.formula]
  exact less_all _ _ _ _ _ hp le

theorem Order.reads {s : ℝ} (a : Sample (Fin (2^D)) T)
    (lab : a.label = index D) (dep : a.d = D)
    (b : Order s f a.j a.k D) (F : Bins T) (eq : ∀ v, F v = f (remaining a.j v)) :
    Reveal.charge a.F b.tree = readsJ a F := by
  rw [b.formula]
  exact exact_charge a lab dep _ _ eq
end
end FlowShop.CurrentPaths.Joint.Orders
