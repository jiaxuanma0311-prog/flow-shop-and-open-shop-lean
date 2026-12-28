import JointLayer
namespace FlowShop.CurrentPaths.Joint.Forest
open Finset Seed Preorder Preorder.Meter
noncomputable section
structure Pool where
  U : Type
  [ft : Fintype U]
  [ne : Nonempty U]
attribute [instance] Pool.ft Pool.ne
def chain (D : ℕ) (W : Type) [Fintype W] [Nonempty W] : ℕ → Pool
  | 0 => { U := Bits D }
  | n+1 => { U := (chain D W n).U × W }
variable {cfg : Config} {V A W : Type} {T D d n P : ℕ}
    {coin : A → Mode} [Fintype A] [Nonempty A]
    [Fintype W] [Nonempty W] [Fintype V] [Nonempty V]
theorem chain_size (D : ℕ) (W : Type) [Fintype W] [Nonempty W] (n : ℕ) :
    Fintype.card (chain D W n).U = 2^D * Fintype.card W ^ n := by
  induction n with
  | zero =>
    rw [chain]; simp [Bits]
  | succ n ih =>
    rw [chain]
    change Fintype.card ((chain D W n).U × W) = _
    rw [Fintype.card_prod,ih,pow_succ,mul_assoc]
theorem chain_bits (D : ℕ) (W : Type) [Fintype W] [Nonempty W] (n : ℕ) :
    BitsSource (chain D W n).U D := by
  induction n with
  | zero => exact bits_of_card 0 (by rw [chain_size];simp)
  | succ n ih => exact ih.product

def Ports (U V : Type) [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] (P : ℕ) :=
  ∃ port : U → V → U, (∀ v, Function.Bijective (fun u => port u v)) ∧ mixes port (1/(P:ℝ)^300)

theorem all_layers (coins : Coins cfg coin)
    (hp : 2 ≤ P) (w : width (d+1) < 2*P) (sz : 4^(d+1) ≤ P^4)
    (η : 1/(P:ℝ)^100 ≤ cfg.η)
    (table : W → ℕ → A × V) (rows : good table (width (d+1)) (P^500) (1/(P:ℝ)^110))
    (graphs : ∀ i < n, Ports (chain D W i).U V P) :
    Layer cfg (marks (d+1)) (chain D W n).U D T ((d+1)*n) (inflation P (d+1) n) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact layer_zero (chain_bits _ _ _) (inflation_ge _ _ _)
  | succ n ih =>
    obtain ⟨port,perm,mix⟩ := graphs n (by omega)
    exact add_layer coins hp w sz η port perm mix table rows (chain_bits _ _ _)
      (ih (fun i hi => graphs i (by omega)))

variable {U : Type} [Fintype U] [Nonempty U] {s F : ℝ}
theorem Built.whole {tr : Tree cfg Word s} {l r : ℕ} (b : Built D T U F l r tr)
    (hi : r ≤ 2^D) : Built D T U F 0 (2^D) tr := by
  obtain ⟨out,ok,h⟩ := b
  exact ⟨out,fun u => ⟨(ok u).1,fun i e =>
    ⟨Nat.zero_le _,lt_of_lt_of_le ((ok u).2 i e).2 hi⟩⟩,h⟩

theorem selected {B j : ℕ} (layer : Layer cfg (marks (d+1)) U D T B F)
    (nonneg : 0 ≤ F) (bound : D ≤ B)
    (n k : ℕ) (w : Word) (h : w.length+n = D) (b : Bits n) :
    Built D T U F 0 (2^D) (select cfg (marks (d+1)) j n k w b) := by
  have stop (n : ℕ) (v : Word) (e : v.length+n = D) :
      Built D T U F 0 (2^D) (grow cfg (marks (d+1)) n j v 0) := by
    refine (layer n j v 0 (by omega) e (by simp [marks])).whole ?_
    unfold past
    rw [← e,pow_add]
    exact Nat.mul_le_mul_right _ (below v)
  induction n generalizing k w with
  | zero =>
    cases k with
    | zero => rw [select]; exact stop _ _ h
    | succ => rw [select]; exact cut _ nonneg
  | succ n ih =>
    cases k with
    | zero => rw [select]; exact stop _ _ h
    | succ k =>
      rw [select]
      split <;> exact ih _ _ (by simp; omega) _
end
end FlowShop.CurrentPaths.Joint.Forest
