import JointGridMono
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset
noncomputable section
variable {J T : ℕ} (x : Word → Fin J) (p : Weights J T)

/-- Charge all position bits, even outside the active range of a traversal.
This gives a decreasing function of the starting budget index. -/
def allBits (H : Policy T) : ℕ → ℕ → Word → ℝ
  | 0, _, _ => 0
  | d+1, n, w => allBits H d (n-1) (w++[false]) + allBits H d n (w++[true]) +
      one x d w (H n) univ p

variable {H L : Policy T}
theorem Nested.between (h : Nested H) {i j : ℕ} (le : i ≤ j) :
    Coarsens (H j) (H i) := by
  induction j,le using Nat.le_induction with
  | base => exact ⟨id,rfl⟩
  | succ j _ ih =>
    obtain ⟨g,u⟩ := h j
    obtain ⟨f,v⟩ := ih
    exact ⟨g ∘ f,by rw [u,v];rfl⟩

theorem decreasing (hp : ∀ i, 0 ≤ p i) (hn : Nested H) (d : ℕ) (w : Word) :
    Antitone (fun n => allBits x p H d n w) := by
  induction d generalizing w with
  | zero => exact fun _ _ _ => le_rfl
  | succ d ih =>
    intro i j le
    exact add_le_add (add_le_add (ih _ (Nat.sub_le_sub_right le 1)) (ih _ le))
      (less_info _ _ _ _ hp (hn.between le))

def shift (H : Policy T) (n : ℕ) : Policy T := fun i => H (i-n)
theorem nested_shift (hn : Nested H) (n : ℕ) : Nested (shift H n) :=
  fun _ => hn.between (by omega)

theorem pad (H : Policy T) (d n r : ℕ) (w : Word) (large : d ≤ n) :
    allBits x p H d (n-r) w = cost x (shift H r) d n w univ p := by
  induction d generalizing w n with
  | zero => rfl
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [allBits,show n+1-r-1 = n-r by omega,ih _ _ (by omega),ih (n+1) _ (by omega),cost]
      rfl

theorem envelope {D : ℕ} (p : Weights (2^D) T) (s : ℝ) (hn : Nested H) (n : ℕ) :
    ∃ r : Reveal (Cell (2^D) T), Reveal.full r ∧ Reveal.fair (product s) r ∧
      allBits (index D) p H D n [] = Reveal.charge p r := by
  let a := order D s (shift H D) (n+D) 0 (nested_shift hn D)
  refine ⟨a.tree,a.complete,a.ok,?_⟩
  rw [a.formula,sumCost,← pad _ _ _ _ _ _ _ (by omega),Nat.add_sub_cancel]

variable {m : ℕ}
theorem diff (hp : ∀ i, 0 ≤ p i) (hn : Nested H)
    (extra : ∀ n, Coarsens (H (n+m)) (L n)) (d j : ℕ) (w : Word) :
    cost x H d j w univ p - cost x L d j w univ p ≤
      allBits x p H d j w - allBits x p H d (j+m) w := by
  induction d generalizing j w with
  | zero => exact le_rfl
  | succ d ih =>
    cases j with
    | zero =>
      rw [cost,cost,sub_self]
      exact sub_nonneg.mpr (decreasing x p hp hn _ w (Nat.zero_le _))
    | succ j =>
      rw [cost,cost,allBits,allBits,show j+1+m-1 = j+m by omega,Nat.add_sub_cancel]
      linarith only [ih j (w++[false]), ih (j+1) (w++[true]),
        less_info x d w univ hp (extra (j+1))]

theorem shift_gap (hp : ∀ i, 0 ≤ p i) (hn : Nested H)
    (extra : ∀ n, Coarsens (H (n+m)) (L n)) (d j k : ℕ) (w : Word) :
    sumCost x H j d k w p - sumCost x L j d k w p ≤
      allBits x p H d (j+k) w - allBits x p H d (j+k+m) w := by
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact diff x p hp hn extra 0 j w
    | succ k => exact le_rfl
  | succ d ih =>
    cases k with
    | zero => exact diff x p hp hn extra _ j w
    | succ k =>
      rw [sumCost,sumCost,allBits,allBits,show j+(k+1)-1 = j+k by omega,
        show j+(k+1)+m-1 = j+k+m by omega]
      have h := less_info x d w univ hp (hn.between (Nat.le_add_right (j+(k+1)) m))
      linarith only [ih k (w++[false]),ih (k+1) (w++[true]),h]
end
end FlowShop.CurrentPaths.Joint.Orders
