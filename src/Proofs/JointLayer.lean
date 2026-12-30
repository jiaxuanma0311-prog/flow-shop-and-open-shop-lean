import JointTile
namespace FlowShop.CurrentPaths.Joint.Forest
open Finset Seed Preorder Preorder.Meter
noncomputable section
variable {cfg : Config} {U V A W : Type} {T D d n P : ℕ}
    {coin : A → Mode} [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    [Fintype W] [Nonempty W] [Fintype V] [Nonempty V]

theorem BitsSource.product (src : BitsSource U D) : BitsSource (U × W) D := by
  intro d hd
  obtain ⟨f,h⟩ := src d hd
  refine ⟨fun i => f i.1,?_⟩
  intro g
  rw [mean_product]
  simp only [mean_const]
  exact h g

theorem bits_of_card (a : ℕ) (eq : Fintype.card U = 2^(D+a)) : BitsSource U D := by
  intro d hd
  let e : Bits d × Bits (D+a-d) ≃ U := Fintype.equivOfCardEq (by
    rw [eq,Fintype.card_prod]; simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [← pow_add,Nat.add_sub_of_le (by omega)])
  refine ⟨fun u => (e.symm u).1,?_⟩
  intro f
  have h : mean (fun u => f (e.symm u).1) = mean (fun x : Bits d × Bits (D+a-d) => f x.1) := by
    rw [mean,mean,e.symm.sum_comp (fun x => f x.1),Fintype.card_congr e.symm]
  rw [h,mean_product]
  simp only [mean_const]

theorem inflation_ge (P d n : ℕ) : 1 ≤ inflation P d n :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem add_layer (coins : Coins cfg coin)
    (hp : 2 ≤ P) (w : width (d+1) < 2*P) (sz : 4^(d+1) ≤ P^4)
    (η : 1/(P:ℝ)^100 ≤ cfg.η)
    (port : U → V → U) (perm : ∀ v, Function.Bijective (fun u => port u v))
    (mix : mixes port (1/(P:ℝ)^300)) (table : W → ℕ → A × V)
    (rows : good table (width (d+1)) (P^500) (1/(P:ℝ)^110))
    (src : BitsSource U D)
    (prev : Layer cfg (marks (d+1)) U D T ((d+1)*n) (inflation P (d+1) n)) :
    Layer cfg (marks (d+1)) (U × W) D T ((d+1)*(n+1)) (inflation P (d+1) (n+1)) := by
  intro h j x a hbound full first
  have ready := inflation_ge P (d+1) (n+1)
  cases j with
  | zero => rw [grow]; exact leaf src.product h x full ready
  | succ j =>
    cases h with
    | zero => rw [grow]; exact cut _ (by linarith)
    | succ h =>
      rw [Nat.mul_succ] at hbound
      have dep : h ≤ (d+1)*n+d := by omega
      have child (i : Bool) : (x ++ [i]).length+h = D := by simp; omega
      have leftsub := fill coins src (inflation_ge _ _ _) prev h j _ _ dep (child false) (countdown _ _ first)
      have rightsub := fill coins src (inflation_ge _ _ _) prev h (j+1) _ _ dep (child true) (countdown _ _ first)
      obtain ⟨hl,hm,hr⟩ := range_step x h
      rw [hm] at leftsub
      rw [grow,first,hl,hr]
      exact Placed.close coins rfl hp w sz η port perm mix table rows leftsub rightsub
end
end FlowShop.CurrentPaths.Joint.Forest
