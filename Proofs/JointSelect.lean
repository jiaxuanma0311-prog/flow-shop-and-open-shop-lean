import SeedExistShort
namespace FlowShop.CurrentPaths.Joint.Forest
open Seed Finset
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool
def prepend {n : ℕ} (b : Bool) (x : Bits n) : Bits (n+1) :=
  Fin.cons (α:=fun _ => Bool) b x

theorem split_mean {n : ℕ} (f : Bits (n+1) → ℝ) :
    mean f = (mean (fun x => f (prepend false x)) + mean (fun x => f (prepend true x)))/2 := by
  let e : Bool × Bits n ≃ Bits (n+1) := Fin.consEquiv (fun _ => Bool)
  have step : mean f = mean (fun y => f (e y)) := by
    rw [mean,mean,e.sum_comp f,Fintype.card_congr e]
  rw [step,mean_product,mean,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,add_comm]
  rfl

variable (c : Config) (block : ℕ → Bool) (j : ℕ)
def select : (d : ℕ) → ℕ → Word → Bits d → Tree c Word (cap c j)
  | d, 0, w, _ => grow c block d j w 0
  | 0, _+1, _, _ => .cut (positive c _)
  | d+1, k+1, w, x =>
    if x 0 then select d (k+1) (w ++ [true]) (fun i => x i.succ)
    else select d k (w ++ [false]) (fun i => x i.succ)

theorem selects (d k : ℕ) (w : Word) (f : Tree c Word (cap c j) → ℝ) :
    mean (fun x => f (select c block j d k w x)) = (choose c block j d k w).E f := by
  induction d generalizing k w with
  | zero =>
    cases k <;> simp only [select,mean_const,choose,Law.ptE]
  | succ d ih =>
    cases k with
    | zero => simp only [select,mean_const,choose,Law.ptE]
    | succ k =>
      rw [split_mean,choose,fairE]
      simp only [prepend,select,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,↓reduceIte]
      rw [ih,ih]

theorem covers (d k : ℕ) (w : Word) (i : (choose c block j d k w).Ω) :
    ∃ x, select c block j d k w x = (choose c block j d k w).read i := by
  induction d generalizing k w with
  | zero =>
    cases k <;> exact ⟨fun _ => false,rfl⟩
  | succ d ih =>
    cases k with
    | zero => exact ⟨fun _ => false,rfl⟩
    | succ k =>
      revert i
      rw [choose]
      intro i
      rcases i with a|a|a
      · obtain ⟨x,hx⟩ := ih k (w ++ [false]) a
        refine ⟨prepend false x,?_⟩
        simp only [select,prepend,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,↓reduceIte,hx]
        rfl
      · obtain ⟨x,hx⟩ := ih (k+1) (w ++ [true]) a
        refine ⟨prepend true x,?_⟩
        simp only [select,prepend,Fin.cons_zero,Fin.cons_succ,↓reduceIte,hx]
        rfl
      · obtain ⟨x,hx⟩ := ih k (w ++ [false]) a
        refine ⟨prepend false x,?_⟩
        simp only [select,prepend,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,↓reduceIte,hx]
        rfl
end
end FlowShop.CurrentPaths.Joint.Forest
