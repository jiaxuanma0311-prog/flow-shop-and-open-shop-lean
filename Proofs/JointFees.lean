import JointGrid
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset
noncomputable section
variable {J T : ℕ} (x : Word → Fin J)
abbrev Policy (T : ℕ) := ℕ → Bin T
def Nested (H : Policy T) := ∀ j, Coarsens (H (j+1)) (H j)
def one (d : ℕ) (w : Word) (h : Bin T) (S : Finset (Clock T)) (p : Weights J T) :=
  ∑ i, fork (grid x d (w++[false]) (block S h i) p) (grid x d (w++[true]) (block S h i) p)

theorem one_blocks (d : ℕ) (w : Word) {f h : Bin T} (r : Coarsens h f)
    (S : Finset (Clock T)) (p : Weights J T) :
    ∑ i, one x d w f (block S h i) p = one x d w f S p := by
  obtain ⟨g,rfl⟩ := r
  have eq (i j : Clock T) :
      block (block S (g ∘ f) i) f j = if g j = i then block S f j else ∅ := by
    ext t
    by_cases ht : f t = j
    · by_cases e : g j = i <;> simp [block,ht,e]
    · by_cases e : g j = i <;> simp [block,ht,e]
  unfold one
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem (g j) (mem_univ _)]
  · simp [eq]
  intro i _ ne
  simp [eq,Ne.symm ne,grid,fork,FlowShop.Entropy.h]

def cost (H : Policy T) : ℕ → ℕ → Word → Finset (Clock T) → Weights J T → ℝ
  | 0, _, _, _, _ => 0
  | _+1, 0, _, _, _ => 0
  | d+1, j+1, w, S, p =>
    cost H d j (w++[false]) S p + cost H d (j+1) (w++[true]) S p +
    one x d w (H (j+1)) S p

theorem empty (H : Policy T) (d j : ℕ) (w : Word) (p : Weights J T) :
    cost x H d j w ∅ p = 0 := by
  induction d generalizing j w with
  | zero => rfl
  | succ d ih =>
    cases j <;> simp [cost,one,ih,block,grid,fork,FlowShop.Entropy.h]

theorem costs (H : Policy T) (nest : Nested H) (d j : ℕ) (w : Word)
    (S : Finset (Clock T)) (p : Weights J T) {h : Bin T} (r : Coarsens h (H j)) :
    ∑ i, cost x H d j w (block S h i) p = cost x H d j w S p := by
  induction d generalizing j w with
  | zero => simp [cost]
  | succ d ih =>
    cases j with
    | zero => simp [cost]
    | succ j =>
      have t : Coarsens h (H j) := by
        obtain ⟨a,ha⟩ := r
        obtain ⟨b,hb⟩ := nest j
        exact ⟨a ∘ b,by rw [ha,hb];rfl⟩
      simp only [cost,sum_add_distrib,ih j _ t,ih (j+1) _ r,one_blocks x d w r]
end
end FlowShop.CurrentPaths.Joint.Orders
