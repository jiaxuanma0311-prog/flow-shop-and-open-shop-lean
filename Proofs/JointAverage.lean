import JointScales
import JointFamilyNew
import JointLabel
import JointPotentialStart
namespace FlowShop.CurrentPaths.Joint
open Forest Records Records.Sample Table Finset
noncomputable section
theorem Forest.depth_bound (c : Config) (b : ℕ → Bool) (j d k : ℕ) (w : Word) :
    (choose c b j d k w).E (fun tr => (tr.depth:ℝ)) ≤ d := by
  have zero (n) (v) : (choose c b j n 0 v).E (fun tr => (tr.depth:ℝ)) ≤ n := by
    rw [choose,Law.ptE]
    exact_mod_cast (growth b c n j v 0).1
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => exact zero _ _
    | succ k => simp [choose,Tree.depth]
  | succ d ih =>
    cases k with
    | zero => exact zero _ _
    | succ k =>
      rw [choose,fairE,Nat.cast_add,Nat.cast_one]
      linarith [ih k (w ++ [false]),ih (k+1) (w ++ [true])]

namespace Endpoints
variable {T : ℕ} {Z : Type} (a : Sample Z T) (small : a.cfg.β ≤ 1/4)
def roots := choose a.cfg a.block a.j a.d a.k []
def Y (H : Bins T) :=
  (roots a).E (fun tr => totalX a.step small H tr (Law.pt a.start) [])
def C (H : Bins T) :=
  (roots a).E (fun tr => totalC a.step small H tr (Law.pt a.start) [])
theorem avg_bounds (H : Bins T) :
    0 ≤ Y a small H ∧ Y a small H ≤ 2*((a.d:ℝ)+1) ∧ 0 ≤ C a small H := by
  have p := fun tr => total_bounds a.step small H tr (Law.pt a.start) [] (s:=cap a.cfg a.j)
  unfold Y C
  refine ⟨?_,?_,?_⟩
  · rw [← (roots a).constE 0]
    exact Law.mono _ (fun i => (p _).1)
  · refine le_trans ((roots a).mono (g:=fun tr => 2*((tr.depth:ℝ)+1)) (fun _ => (p _).2.1)) ?_
    rw [Law.scale,Law.plus,Law.constE]
    exact mul_le_mul_of_nonneg_left (add_le_add (depth_bound a.cfg a.block a.j a.d a.k []) le_rfl) (by norm_num)
  · rw [← (roots a).constE 0]
    exact Law.mono _ (fun i => (p _).2.2)

theorem avg_recur (H Q F : Bins T)
    (nxt : ∀ w i, Coarsens (H (i::w)) (Q w)) (fin : ∀ w, Coarsens (Q w) (F w)) :
    Y a small H ≤ (2+6*a.cfg.η*a.d+3*C a small F)+(1-a.cfg.β/4)*Y a small Q := by
  unfold Y C
  refine le_trans ((roots a).mono (g:=fun tr => 2 +
    (1-a.cfg.β/4)*totalX a.step small Q tr (Law.pt a.start) [] +
    3*totalC a.step small F tr (Law.pt a.start) [] + 6*a.cfg.η*tr.depth) ?_) ?_
  · intro i
    refine (recur a.step small H Q F nxt fin _ _ _).trans ?_
    exact add_le_add (add_le_add (add_le_add (dist_le _ _ _) le_rfl) le_rfl) le_rfl
  simp only [Law.plus,Law.scale,Law.constE]
  have h : (roots a).E (fun tr => (tr.depth:ℝ)) ≤ a.d := depth_bound _ _ _ _ _ _
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) a.cfg.nn)]
end Endpoints

namespace Family.Generator
variable {I U : Type} {d L P : ℕ}
theorem start_estimate (g : Generator (2^d) L P I U) (hd : g.d = d)
    (hl : g.label = Forest.index d) (A : Finset (ℕ × ℕ)) (k : I)
    (h : (A.card:ℝ)/(↑(2^d:ℕ):ℝ) < cap g.c g.j) :
    Reveal.kl (g.sample A k).F (refLaw A (cap g.c g.j)) ≤
      (Real.log 2+1) + ∑ z, Occupancy.charge (g.sample A k) z := by
  refine Occupancy.kl_initial (g.sample A k) A
    (fun x t b => (Greedy.valid A (g.label x).val t b).1)
    (fun x t b => (Greedy.valid A (g.label x).val t b).2) ?_ (by positivity) h
  intro i
  simp only [base,sample,hl,hd]
  exact index_uniform d i
end Family.Generator
end
end FlowShop.CurrentPaths.Joint
