import JointLoss
namespace FlowShop.CurrentPaths.Joint
open Finset Real Trace
noncomputable section
variable {X : Type*} {T : ℕ} {c : Config} {s δ : ℝ}

def fair (p q : Law X) : Law X :=
  Law.fork 0 le_rfl (by norm_num) p q p
theorem fairE (p q : Law X) (f : X → ℝ) :
    (fair p q).E f = (p.E f + q.E f)/2 := by rw [fair,Law.forkE]; ring

namespace Forest
abbrev Word := List Bool

def uniform : ℕ → Word → Law Word
  | 0, w => Law.pt w
  | d+1, w => fair (uniform d (w ++ [false])) (uniform d (w ++ [true]))
def cap (c : Config) : ℕ → ℝ
  | 0 => 1
  | j+1 => (1+2*c.β)*cap c j
theorem positive (c : Config) (j : ℕ) : 0 < cap c j := by
  have := c.lo
  induction j with
  | zero => rw [cap]; norm_num
  | succ j ih => rw [cap]; positivity

/-- The argument of block is the depth from the selected root, not the
absolute depth. This allows correction precisely at multiples of g. -/
def grow (c : Config) (block : ℕ → Bool) :
    ℕ → (j : ℕ) → Word → ℕ → Tree c Word (cap c j)
  | d, 0, w, _ => Tree.leaf (uniform d w)
  | 0, _+1, _, _ => .cut (positive c _)
  | d+1, j+1, w, a => .node (l:=cap c j) rfl (block a)
      (grow c block d j (w ++ [false]) (a+1)) (grow c block d (j+1) (w ++ [true]) (a+1))

/-- At depth zero, reaching the requested zero and failing to reach
it are different cases, even when the budget is one. -/
def choose (c : Config) (block : ℕ → Bool) (j : ℕ) :
    ℕ → ℕ → Word → Law (Tree c Word (cap c j))
  | d, 0, w => Law.pt (grow c block d j w 0)
  | 0, _+1, _ => Law.pt (.cut (positive c _))
  | d+1, k+1, w => fair (choose c block j d k (w ++ [false]))
      (choose c block j d (k+1) (w ++ [true]))

def tail (d j : ℕ) : ℝ := (2/3:ℝ)^d * 3^j
theorem tail_nn (d j : ℕ) : 0 ≤ tail d j := by unfold tail; positivity
theorem tail_zero (j : ℕ) : 1 ≤ tail 0 j := by
  simp only [tail,pow_zero,one_mul]
  exact one_le_pow₀ (by norm_num)
theorem tail_succ (d j : ℕ) : (tail d j + tail d (j+1))/2 = tail (d+1) (j+1) := by
  simp only [tail,pow_succ]
  ring
variable (block : ℕ → Bool)

theorem leaf_eq (c : Config) (d : ℕ) (w : Word) (a : ℕ) :
    (grow c block d 0 w a).depth = 0 ∧ (grow c block d 0 w a).cutFraction = 0 := by
  rw [grow]
  exact ⟨rfl,rfl⟩

theorem growth (c : Config) (d j : ℕ) (w : Word) (a : ℕ) :
    (grow c block d j w a).depth ≤ d ∧
    (grow c block d j w a).cutFraction ≤ tail d j := by
  induction d generalizing j w a with
  | zero =>
    cases j with
    | zero => rw [(leaf_eq block c _ _ _).1,(leaf_eq block c _ _ _).2]; exact ⟨le_rfl,tail_nn _ _⟩
    | succ j => rw [grow,Tree.depth,Tree.cutFraction]; exact ⟨le_rfl,tail_zero _⟩
  | succ d ih =>
    cases j with
    | zero =>
      rw [(leaf_eq block c _ _ _).1,(leaf_eq block c _ _ _).2]
      exact ⟨Nat.zero_le _,tail_nn _ _⟩
    | succ j =>
      rw [grow,Tree.depth,Tree.cutFraction]
      obtain ⟨x,y⟩ := ih j (w ++ [false]) (a+1)
      obtain ⟨u,v⟩ := ih (j+1) (w ++ [true]) (a+1)
      exact ⟨Nat.succ_le_succ (max_le x u),
        (div_le_div_of_nonneg_right (add_le_add y v) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
          (tail_succ d j)⟩

theorem loss_budget (c : Config) (d k j : ℕ) (w : Word) (dp : 0 < δ) :
    (choose c block j d k w).E (fun tr => tr.cutFraction+tr.depth*δ)
      ≤ tail d (j+k)+d*δ := by
  have start (d : ℕ) (w : Word) :
      (choose c block j d 0 w).E (fun tr => tr.cutFraction+tr.depth*δ)
      ≤ tail d (j+0)+d*δ := by
    rw [choose,Law.ptE,Nat.add_zero]
    obtain ⟨h,g⟩ := growth block c d j w 0
    exact add_le_add g (mul_le_mul_of_nonneg_right (by exact_mod_cast h) dp.le)
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact start _ _
    | succ k => simpa [choose,Tree.depth,Tree.cutFraction] using tail_zero (j+(k+1))
  | succ d ih =>
    cases k with
    | zero => exact start _ _
    | succ k =>
      rw [choose,fairE]
      have h := ih k (w ++ [false])
      have g := ih (k+1) (w ++ [true])
      rw [← Nat.add_assoc] at g ⊢
      push_cast
      linarith [tail_succ d (j+k)]
end Forest
end
end FlowShop.CurrentPaths.Joint

