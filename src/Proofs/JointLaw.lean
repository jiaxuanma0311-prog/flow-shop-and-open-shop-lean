import BinaryTree
import Mathlib.Analysis.SpecialFunctions.Exp
/-! Finite probability spaces for the reference traversal. Distinct
histories with the same clock need not have the same surviving records. -/
namespace FlowShop.CurrentPaths.Joint
open FlowShop.ResetKernel Finset
noncomputable section
structure Law (α : Type*) where
  Ω : Type
  fin : Fintype Ω
  w : Ω → ℝ
  nn : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1
  read : Ω → α
attribute [instance] Law.fin
namespace Law
variable {α : Type*} {γ : Type*}
def E (p : Law α) (f : α → ℝ) : ℝ := ∑ i, p.w i * f (p.read i)
theorem norm (p : Law α) : HasSum p.w 1 := p.one ▸ hasSum_fintype p.w

theorem mono (p : Law α) {f g : α → ℝ}
    (h : ∀ i, f (p.read i) ≤ g (p.read i)) : p.E f ≤ p.E g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i))
@[simp] theorem constE (p : Law α) (a : ℝ) : p.E (fun _ => a) = a := by
  simp [E,← sum_mul,p.one]
theorem plus (p : Law α) (f g : α → ℝ) :
    p.E (fun i => f i + g i) = p.E f + p.E g := by simp [E,mul_add,sum_add_distrib]
theorem minus (p : Law α) (f g : α → ℝ) :
    p.E (fun i => f i - g i) = p.E f - p.E g := by simp [E,mul_sub,sum_sub_distrib]
theorem scale (p : Law α) (a : ℝ) (f : α → ℝ) :
    p.E (fun i => a*f i) = a*p.E f := by
  simp only [E,mul_sum,mul_left_comm a]
def pt (x : α) : Law α where
  Ω := Unit
  fin := inferInstance
  w _ := 1
  nn _ := zero_le_one
  one := by simp
  read _ := x
@[simp] theorem ptE (x : α) (f : α → ℝ) : (pt x).E f = f x := by
  exact (pt x).constE (f x)
def map (p : Law α) (f : α → γ) : Law γ := ⟨p.Ω,p.fin,p.w,p.nn,p.one,fun z => f (p.read z)⟩
theorem mapE (p : Law α) (f : α → γ) (g : γ → ℝ) :
    (p.map f).E g = p.E (fun x => g (f x)) := rfl

def bind (p : Law α) (g : α → Law γ) : Law γ where
  Ω := Σ i, (g (p.read i)).Ω
  fin := inferInstance
  w z := p.w z.1 * (g (p.read z.1)).w z.2
  nn z := mul_nonneg (p.nn _) ((g _).nn _)
  one := by simp [Fintype.sum_sigma,← mul_sum,Law.one]
  read z := (g (p.read z.1)).read z.2
theorem bindE (p : Law α) (g : α → Law γ) (f : γ → ℝ) :
    (p.bind g).E f = p.E (fun i => (g i).E f) := by
  simp only [E,bind,Fintype.sum_sigma,mul_sum,mul_assoc]

def fork (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2) (p q r : Law α) : Law α where
  Ω := p.Ω ⊕ q.Ω ⊕ r.Ω
  fin := inferInstance
  w := Sum.elim (fun i => 1/2*p.w i)
    (Sum.elim (fun i => (1/2-b)*q.w i) (fun i => b*r.w i))
  nn := by
    rintro (i|i|i)
    · exact mul_nonneg (by norm_num) (p.nn i)
    · exact mul_nonneg (sub_nonneg.mpr hu) (q.nn i)
    · exact mul_nonneg hb (r.nn i)
  one := by simp [Fintype.sum_sum_type,← mul_sum,Law.one]; ring
  read := Sum.elim p.read (Sum.elim q.read r.read)
theorem forkE {b : ℝ} {hb : 0 ≤ b} {hu : b ≤ 1/2} (p q r : Law α) (f : α → ℝ) :
    (fork b hb hu p q r).E f = 1/2*p.E f + (1/2-b)*q.E f + b*r.E f := by
  simp only [E,fork,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc,add_assoc]

variable {T : ℕ}
def trim (p : Law α) (y : α → Fin (T+2)) (erase : α → α)
    (η : ℝ) (lo : 0 ≤ η) (hi : η ≤ 1) : Law α where
  Ω := p.Ω × Bool
  fin := inferInstance
  w := weight p.w (fun i => y (p.read i)) η
  nn := nonneg p.nn p.norm lo hi
  one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,add_comm (weight _ _ _ (_,true)),pair_weight,Law.one]
  read z := if z.2 then erase (p.read z.1) else p.read z.1

variable (p : Law α) (y : α → Fin (T+2)) (erase : α → α)
    {η : ℝ} (lo : 0 ≤ η) (hi : η ≤ 1)
theorem trimE (f : α → ℝ) :
    (p.trim y erase η lo hi).E f = p.E f +
      ∑ i, weight p.w (fun a => y (p.read a)) η (i,true) *
        (f (erase (p.read i)) - f (p.read i)) := by
  simp only [E,trim,Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,↓reduceIte]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  linear_combination f (p.read i) * pair_weight p.w (fun a => y (p.read a)) η i

theorem unchanged (f : α → ℝ) (e : ∀ a, f (erase a) = f a) :
    (p.trim y erase η lo hi).E f = p.E f := by simp [trimE,e]

theorem trimCDF (t : Fin (T+2)) (same : ∀ x, y (erase x) = t)
    (later : ∀ z, t ≤ y (p.read z)) (u : ℕ) :
    let q := p.trim y erase η lo hi
    cdf q.w (fun i => y (q.read i)) u =
      if t.val < u then min 1 (cdf p.w (fun i => y (p.read i)) u + η) else 0 := by
  have h : (fun i => y ((p.trim y erase η lo hi).read i)) =
      output t (fun i => y (p.read i)) := by
    funext z
    simp only [trim,output]
    split <;> simp [same]
  dsimp only
  rw [h]
  exact cdf_output p.nn p.norm lo hi later u
end Law
end
end FlowShop.CurrentPaths.Joint

