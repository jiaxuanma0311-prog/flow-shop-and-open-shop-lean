import JointReadTest
import JointAverage
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest
noncomputable section
variable {T : ℕ} {c : Config} {s : ℝ}

def gain (u : Word → Clock T → ℝ) (d : ℕ) (w : Word) (g : Word → Clock T → ℝ) :=
  (uniform d w).E (fun x => ∑ t, g x t * u x t)
def budget (u : Word → Clock T → ℝ) (d : ℕ) (w : Word) := 1 - gain u d w (fun _ _ => 1)
def marked (u : Word → Clock T → ℝ) (d : ℕ) (w : Word) (h : Bin T) (i : Clock T) :=
  gain u d w (fun _ => ind h i) + budget u d w * ind h i (Fin.last (T+1))
def Below (u : Word → Clock T → ℝ) (d : ℕ) (w : Word)
    (p : Law (Trace Word T)) (s : ℝ) :=
  ∀ g : Word → Clock T → ℝ, (∀ x t, 0 ≤ g x t) →
    s * gain u d w g ≤ p.E (count (fun e => g e.x e.b))

variable (u : Word → Clock T → ℝ) (d : ℕ) (w : Word)
theorem halves (g : Word → Clock T → ℝ) :
    gain u (d+1) w g = (gain u d (w++[false]) g+gain u d (w++[true]) g)/2 := by
  rw [gain,uniform,fairE]; rfl
theorem split_budget :
    budget u (d+1) w = (budget u d (w++[false])+budget u d (w++[true]))/2 := by
  unfold budget
  rw [halves]
  ring
theorem norm_marked (h : Bin T) : ∑ i, marked u d w h i = 1 := by
  simp only [marked,sum_add_distrib,← mul_sum,gain,Law.interchange]
  have ev (x : Word) : (∑ i, ∑ t, ind h i t * u x t) = ∑ t, u x t := by
    rw [sum_comm]
    simp [ind]
  simp only [ev]
  simp [budget,gain,ind]
theorem mark_test (h : Bin T) (f : Clock T → ℝ) :
    (∑ i, f i * marked u d w h i) =
      gain u d w (fun _ t => f (h t)) + budget u d w * f (h (Fin.last (T+1))) := by
  simp only [marked,mul_add,sum_add_distrib,gain,← Law.scale,Law.interchange]
  have ev (x : Word) : (∑ i, f i * ∑ t, ind h i t * u x t) = ∑ t, f (h t) * u x t := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [ind]
  simp only [ev]
  simp [ind,mul_comm]

def emit (step : Word → Clock T → Clock T) (tr : Tree c Word s) (e : Law (Clock T)) :=
  e.bind (Tree.run step tr)
variable (step : Word → Clock T → Clock T) (tr : Tree c Word s) (e : Law (Clock T))
theorem nonnegative (adv : ∀ x t, t ≤ step x t) (below : Below u d w (emit step tr e) s) :
    0 ≤ budget u d w := by
  have h := below (fun _ _ => 1) (by intros; norm_num)
  have eq : count (X:=Word) (T:=T) (fun _ => 1) = size := by
    funext i
    simp [count,size]
  rw [eq,emit,Law.bindE] at h
  have le : e.E (fun t => (Tree.run step tr t).E size) ≤ s := by
    refine (e.mono (g:=fun _ => s) ?_).trans_eq (e.constE _)
    intro i
    let t := e.read i
    have r := (Tree.stats step tr t).first
    apply le_trans _ r.le
    exact Law.mono _ (fun j => (Tree.valid step adv tr t j).bounded)
  exact sub_nonneg.mpr (by simpa using (le_of_mul_le_mul_left
    ((h.trans le).trans_eq (mul_one s).symm) tr.positive))

theorem l1_test {X : Type} [Fintype X] (a b : X → ℝ) (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1)
    {D : ℝ} (est : ∀ f : X → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      ∑ i, f i * a i ≤ (∑ i, f i * b i) + D) : ∑ i, |a i-b i| ≤ 2*D := by
  let f := fun i => if b i ≤ a i then (1:ℝ) else 0
  have h := est f (by intro i; unfold f; split <;> norm_num)
    (by intro i; unfold f; split <;> norm_num)
  have eq (i) : |a i-b i| = 2*(f i * a i-f i*b i)-(a i-b i) := by
    unfold f
    split
    · next ge => rw [abs_of_nonneg (sub_nonneg.mpr ge)]; ring
    · next lt => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge lt))]; ring
  simp only [eq,sum_sub_distrib,← mul_sum,ha,hb]
  linarith

theorem node_error (adv : ∀ x t, t ≤ step x t)
    (below : Below u d w (emit step tr e) s) (h : Bin T) :
    ∑ i, |marked u d w h i - law (finish e (Tree.run step tr)) h i| ≤
      2 * (tr.depth * (2*c.η) + budget u d w) := by
  apply l1_test _ _ (norm_marked _ _ _ _) (law_total _ _)
  intro f f0 f1
  rw [mark_test,end_eq,test_eq]
  rw [← add_assoc]
  apply add_le_add _ (mul_le_of_le_one_right (nonnegative u d w step tr e adv below) (f1 _))
  have a := below (fun _ t => f (h t)) (fun _ _ => f0 _)
  rw [emit,Law.bindE] at a
  have b := e.mono (f:=fun t => (Tree.run step tr t).E (tally (fun z => f (h z))))
    (g:=fun t => s*(after (Tree.run step tr) (fun z => f (h z)) t+tr.depth*(2*c.η)))
    (fun _ => read_test step _ (fun _ => f0 _) (fun _ => f1 _) tr _)
  rw [Law.scale,Law.plus,Law.constE] at b
  exact le_of_mul_le_mul_left (a.trans b) tr.positive
end
end FlowShop.CurrentPaths.Joint.Endpoints
