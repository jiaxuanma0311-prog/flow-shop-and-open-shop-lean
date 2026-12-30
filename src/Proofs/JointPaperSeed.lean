import JointGenerator
namespace FlowShop.CurrentPaths.Joint.Family
open Seed Forest Preorder Preorder.Meter
noncomputable section
variable {A V W : Type} [Fintype A] [Nonempty A] [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] {P b a α : ℕ}

def levels (D P : ℕ) := D/P.log2+1
abbrev Body (D P : ℕ) (W : Type) [Fintype W] [Nonempty W] :=
  Bits D × (chain D W (levels D P)).U

theorem boundaries (hp : 4 ≤ P) (d : ℕ) (hd : 2 ≤ d) :
    2 ≤ P.log2 ∧ width P.log2 < 2*P ∧ 4^P.log2 ≤ P^4 ∧
    d ≤ P.log2 * levels d P ∧ levels d P ≤ d := by
  have sz : 2^P.log2 ≤ P := Nat.log2_self_le (by omega)
  have h : 2 ≤ P.log2 := by
    by_contra! u
    have z := (Nat.log2_lt (by omega : P ≠ 0)).mp u
    norm_num at z
    omega
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [width,pow_succ]
    have : 0 < 2^P.log2 := by positivity
    omega
  · rw [show 4 = (2:ℕ)^2 by rfl,← pow_mul,Nat.mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left sz _).trans (Nat.pow_le_pow_right (by omega) (by decide))
  · rw [levels,Nat.mul_succ]
    have := Nat.mod_lt d (show 0 < P.log2 by omega)
    have := Nat.mod_add_div d P.log2
    omega
  · unfold levels
    have z := (Nat.mul_le_mul_right (d/P.log2) h).trans (Nat.mul_div_le d P.log2)
    omega

theorem body_size (d P α : ℕ) :
    Fintype.card (Body d P (Existence.Rows P α)) =
      2^(2*d + levels d P * Existence.rowBits P α) := by
  rw [Fintype.card_prod,chain_size]
  simp only [Bits,Existence.Rows,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  rw [←pow_mul,←pow_add,←pow_add]
  congr 1
  ring

theorem paper_generator (hb : 2 ≤ b) (hp : 2 ≤ P)
    (large : 240*depthFactor (2^b) ≤ P) (ha : 1 ≤ a) (ap : a ≤ P)
    {coin : A → Mode} (coins : Coins (dyadic b P hb hp) coin)
    (table : W → ℕ → A × V)
    (rows : good table (width P.log2) (P^500) (1/(P:ℝ)^110))
    (graphs : ∀ i < levels (D b P) P, Ports (chain (D b P) W i).U V P) :
    ∃ g : Generator (2^(D b P)) (4^a) P (Fin (2^P.log2)) (Body (D b P) P W),
      g.c = dyadic b P hb hp ∧ g.d = D b P ∧ g.label = Forest.index (D b P) ∧
      g.index = Fin.val ∧ g.block = marks P.log2 ∧
      (∀ k u, Interval 0 (2^(D b P)) (g.raw k u)) ∧
      (∀ k, (draw (Body (D b P) P W)).E (fun u => ((g.raw k u).length:ℝ)) ≤
        (↑(4^a:ℕ):ℝ)*(3/10:ℝ)) ∧
      (∀ k, (draw (Body (D b P) P W)).E (fun u => ((g.raw k u).length:ℝ)) ≤
        (↑(4^a:ℕ):ℝ)/4*(1+1/(P:ℝ))) ∧ (∀ H k, Nonempty (g.Alignment H k)) ∧
      g.j < 2*(2^b)*P ∧ cap g.c g.j ≤ (4:ℝ)^a/4 := by
  let c := dyadic b P hb hp
  have small : c.β ≤ 1/4 := by
    change 1/(2:ℝ)^b ≤ _
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  obtain ⟨j,hj,lo,hi,_⟩ := Forest.budget (c:=c) (Forest.doubling (c:=c) (b:=b) rfl) small ha ap
  have h4 : 4 ≤ P := by unfold depthFactor at large; omega
  have dd : 2 ≤ D b P := hp.trans (Nat.le_mul_of_pos_left _ (by unfold depthFactor; omega))
  obtain ⟨h,w,sz,room,fit⟩ := boundaries h4 _ dd
  have errors (k : Fin (2^P.log2)) :
      Forest.tail (D b P) (j+k.val)+(D b P:ℝ)*(2/(P:ℝ)^50) ≤ 1/60 :=
    Forest.error hj (k.isLt.trans_le (Nat.log2_self_le (by omega))) large
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (show P.log2 ≠ 0 by omega)
  rw [he] at w sz room rows
  have ly := all_layers (T:=4^a*P) coins hp w sz (le_refl _) table rows graphs
  obtain ⟨g,eq,gj,dep,lab,idx,bl,ord,short,align⟩ :=
    generate hp w fit (depth_square large) room ly (dyadic_small _ _ hb hp) errors
      (by simpa using lo.le) (by simpa using hi)
  exact ⟨g,eq,dep,lab,idx,bl.trans (congrArg marks he.symm),ord,short,align.1,align.2,by rwa [gj],by rwa [gj,eq]⟩
end
end FlowShop.CurrentPaths.Joint.Family
