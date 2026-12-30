import JointLaunch
import JointLayout
namespace FlowShop.CurrentPaths.Joint.Forest
open Seed Finset Kernel Preorder Preorder.Meter
noncomputable section
variable {c : Config} {s F : ℝ} {U V : Type} {l m r T D : ℕ}
def extend : (d : ℕ) → Word → Bits d → Word
  | 0, w, _ => w
  | d+1, w, b => extend d (w ++ [b 0]) (fun i => b i.succ)

theorem extendE (d : ℕ) (w : Word) (f : Word → ℝ) :
    mean (fun x => f (extend d w x)) = (uniform d w).E f := by
  induction d generalizing w with
  | zero => simp [extend,uniform,mean_const]
  | succ d ih =>
    rw [split_mean,uniform,fairE]
    simp only [extend,prepend,Fin.cons_zero,Fin.cons_succ,ih]

def left (w : Word) (n : ℕ) := idx w * 2^n
def past (w : Word) (n : ℕ) := (idx w+1) * 2^n
theorem extendI (d : ℕ) (w : Word) (b : Bits d) :
    left w d ≤ idx (extend d w b) ∧ idx (extend d w b) < past w d ∧
    (extend d w b).length = w.length+d := by
  induction d generalizing w with
  | zero => simp [extend,left,past]
  | succ d ih =>
    rw [extend]
    obtain ⟨a,x,t⟩ := ih (w ++ [b 0]) (fun i => b i.succ)
    simp only [List.length_append,List.length_singleton] at t
    refine ⟨?_,?_,by omega⟩ <;> unfold left past at * <;>
      rw [idx_append] at a x <;> rw [pow_succ] <;> cases h : b 0 <;>
      rw [h] at a x <;> simp only [Bool.toNat_false,Bool.toNat_true] at a x <;> linarith

variable [Fintype U] [Nonempty U]
def BitsSource (U : Type) [Fintype U] [Nonempty U] (D : ℕ) :=
  ∀ d ≤ D, ∃ b : U → Bits d, ∀ f : Bits d → ℝ, mean (fun u => f (b u)) = mean f

def step (D T : ℕ) (A : Finset (ℕ × ℕ)) (w : Word) : Clock T → Clock T :=
  Greedy.step A (index D w).val

def Built (D T : ℕ) (U : Type) [Fintype U] [Nonempty U] (F : ℝ)
    (l r : ℕ) (tr : Tree c Word s) : Prop :=
  ∃ out : U → List ℕ, (∀ u, Interval l r (out u)) ∧
    (draw U).E (fun u => ((out u).length:ℝ)) ≤ s*F ∧
    ∀ A : Finset (ℕ × ℕ), ∃ p : K T, Implements (step D T A) tr p ∧
      ∀ t (f : Clock T → ℝ), (draw U).E (fun u => f (Greedy.run A (out u) t)) = (p t).E f

theorem cut (h : 0 < s) (n : 0 ≤ F) : Built D T U F l r (.cut h : Tree c Word s) := by
  refine ⟨fun _ => [],fun _ => empty_interval _ _,?_,fun _ => ⟨Law.pt,.cut h,?_⟩⟩
  · simp; exact mul_nonneg h.le n
  · intro t f; simp [Greedy.run]

theorem leaf (src : BitsSource U D) (d : ℕ) (w : Word) (h : w.length+d = D)
    (n : 1 ≤ F) : Built D T U F (left w d) (past w d) (.leaf (uniform d w) : Tree c Word 1) := by
  obtain ⟨b,hb⟩ := src d (by omega)
  let out := fun u => [(index D (extend d w (b u))).val]
  refine ⟨out,?_,?_,?_⟩
  · intro u
    obtain ⟨a,x,p⟩ := extendI d w (b u)
    have upper := below (extend d w (b u))
    rw [p,h] at upper
    simp [out,Interval,index,Nat.mod_eq_of_lt upper,a,x]
  · simpa [out] using n
  · intro A
    refine ⟨_,.leaf _,?_⟩
    intro t f
    rw [Law.mapE,drawE,← extendE]
    exact hb (fun y => f (step D T A (extend d w y) t))
end
end FlowShop.CurrentPaths.Joint.Forest
