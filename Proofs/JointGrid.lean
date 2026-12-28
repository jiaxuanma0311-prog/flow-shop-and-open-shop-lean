import JointPrefixEntropy
import JointReference
import Transfer
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset
noncomputable section
variable {X : Type} {J T : ℕ}
def Built (q : X → ℝ) (m c : (X → ℝ) → ℝ) : Prop :=
  (∀ p, m p = 0 ∧ c p = 0) ∨
    ∃ r : Reveal X, Reveal.fair q r ∧ ∀ p, Reveal.mass p r = m p ∧ Reveal.charge p r = c p

theorem Built.add {q : X → ℝ} {m n c d : (X → ℝ) → ℝ}
    (a : Built q m c) (b : Built q n d) :
    Built q (fun p => m p + n p) (fun p => c p + d p) := by
  rcases a with z|⟨r,ok,hr⟩
  · simpa only [fun p => (z p).1,fun p => (z p).2,zero_add] using b
  rcases b with z|⟨s,yes,hs⟩
  · simp only [fun p => (z p).1,fun p => (z p).2,add_zero]
    exact Or.inr ⟨r,ok,hr⟩
  right
  refine ⟨.node false r s,⟨ok,yes,by simp⟩,?_⟩
  intro p
  simp [Reveal.charge,Reveal.mass,(hr p).1,(hr p).2,(hs p).1,(hs p).2]

theorem total {I : Type} (V : Finset I) (q : X → ℝ)
    (m c : I → (X → ℝ) → ℝ) (build : ∀ i ∈ V, Built q (m i) (c i)) :
    Built q (fun p => ∑ i ∈ V, m i p) (fun p => ∑ i ∈ V, c i p) := by
  classical
  induction V using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert i V hn ih =>
    simp only [sum_insert hn]
    exact (build i (by simp)).add (ih fun j h => build j (by simp [h]))

abbrev Weights (J T : ℕ) := Cell J T → ℝ
def grid (x : Word → Fin J) (d : ℕ) (w : Word) (S : Finset (Clock T)) (p : Weights J T) :=
  (2:ℝ)^d * (uniform d w).E (fun l => ∑ t ∈ S, p (x l,t))

theorem grid_split (x : Word → Fin J) (d : ℕ) (w : Word) (S : Finset (Clock T)) (p : Weights J T) :
    grid x (d+1) w S p = grid x d (w++[false]) S p + grid x d (w++[true]) S p := by
  rw [grid,uniform,fairE,pow_succ,grid,grid]
  ring

def block (S : Finset (Clock T)) (h : Bin T) (i : Clock T) :=
  S.filter fun t => h t = i
theorem grid_blocks (x : Word → Fin J) (d : ℕ) (w : Word) (S : Finset (Clock T))
    (p : Weights J T) (h : Bin T) :
    ∑ i, grid x d w (block S h i) p = grid x d w S p := by
  simp only [grid,← mul_sum,Law.interchange]
  have eq (v : Word) : ∑ i, ∑ t ∈ block S h i, p (x v,t) = ∑ t ∈ S, p (x v,t) := by
    simp only [block,sum_filter]
    rw [sum_comm];simp
  simp only [eq]

theorem grid_fair (x : Word → Fin J) (s : ℝ) (d : ℕ) (w v : Word) (S : Finset (Clock T)) :
    grid x d w S (product s) = grid x d v S (product s) := by
  let f := fun y => ∑ t ∈ S, product s (x y,t)
  have eq : f = fun _ => f w := by
    funext y
    rfl
  change (2:ℝ)^d * (uniform d w).E f = (2:ℝ)^d * (uniform d v).E f
  rw [eq,Law.constE,Law.constE]

theorem grid_pos (x : Word → Fin J) (d : ℕ) (w : Word) {S : Finset (Clock T)} (ne : S.Nonempty) :
    0 < grid x d w S (fun _ => 1) := by
  simp only [grid,sum_const,nsmul_eq_mul,Law.constE]
  have h := card_pos.mpr ne
  positivity

theorem leaf (x : Word → Fin J) (w : Word) (S : Finset (Clock T)) (q : Weights J T) :
    Built q (grid x 0 w S) (fun _ => 0) := by
  have h := total S q (fun i p => p (x w,i)) (fun _ _ => 0)
    (fun i _ => Or.inr ⟨.atom (x w,i),trivial, fun p => ⟨rfl,rfl⟩⟩)
  simpa only [show grid x 0 w S = fun p => ∑ t ∈ S, p (x w,t) by
    funext; simp [grid,uniform],sum_const_zero] using h

theorem join {q : Weights J T} {x : Word → Fin J} {d : ℕ} {w : Word} {S : Finset (Clock T)}
    {c r : Weights J T → ℝ} (mark : Bool)
    (a : Built q (grid x d (w++[false]) S) c) (b : Built q (grid x d (w++[true]) S) r)
    (ne : S.Nonempty)
    (eq : mark = true → grid x d (w++[false]) S q = grid x d (w++[true]) S q) :
    Built q (grid x (d+1) w S) (fun p => c p+r p+
      if mark then fork (grid x d (w++[false]) S p) (grid x d (w++[true]) S p) else 0) := by
  obtain ⟨u,ok,hu⟩ := a.resolve_left (fun z => (grid_pos x d _ ne).ne' (z _).1)
  obtain ⟨v,yes,hv⟩ := b.resolve_left (fun z => (grid_pos x d _ ne).ne' (z _).1)
  right
  refine ⟨.node mark u v,⟨ok,yes,?_⟩,?_⟩
  · rw [(hu q).1,(hv q).1];exact eq
  intro p
  simp only [Reveal.mass,Reveal.charge,(hu p).1,(hv p).1,(hu p).2,(hv p).2,grid_split,and_self]
end
end FlowShop.CurrentPaths.Joint.Orders
