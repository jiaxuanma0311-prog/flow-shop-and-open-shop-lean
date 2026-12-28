import GapGameApplyConvert
import GapGameApplyMain

namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
set_option exponentiation.threshold 4200
namespace Raw
variable {n T l d : ℕ} {J : Type} [Fintype J]

theorem count (ht : 16 ≤ T) (large : T^4096 ≤ n) (dim : d+4 ≤ T)
    (hq : Fintype.card J ^64 ≤ n) (hl : l^64 ≤ n)
    {r : ℕ} (rsize : r ≤ l + T^24) :
    Fintype.card (Wires r J d) ^32 ≤ n := by
  let m₀ := max l (Fintype.card J)
  have b : m₀^64 ≤ n := by
    unfold m₀
    rcases le_total l (Fintype.card J) with e|e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  let m := max m₀ (T^24)
  have h : m^64 ≤ n := by
    unfold m
    rcases le_total m₀ (T^24) with e|e
    · rw [max_eq_right e,←pow_mul]
      exact (Nat.pow_le_pow_right (by omega) (by decide : 24*64 ≤ 4096)).trans large
    · rwa [max_eq_left e]
  have v : r ≤ m+m := by unfold m m₀; omega
  have j : Fintype.card J ≤ m := by unfold m m₀; omega
  have len : Fintype.card (Wires r J d) ≤ m*(T^2) := by
    unfold Wires
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    refine (Nat.add_le_add v (Nat.mul_le_mul_right _ j)).trans ?_
    have e : m+m + m*(d+1+(d+2)) = m*(2+(d+1+(d+2))) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_mul]
  apply (Nat.pow_le_pow_left len _).trans
  rw [mul_pow,←pow_mul,sq]
  exact Nat.mul_le_mul h ((Nat.pow_le_pow_right (by omega) (by decide : 2*(32*2) ≤ 4096)).trans large)
end Raw

theorem Described.arity {n : ℕ} {S X K : Type} [Fintype X] [Fintype K] [Nonempty K]
    {bits : S ↪ (K → Bool)} {f : (X → S) → Prop}
    (h : Described n bits f) : Fintype.card X ≤ n := by
  obtain ⟨V,W,_,size,_⟩ := h
  have v : records V ≤ n := (Nat.le_mul_of_pos_right _ (by omega : 0 < 4+2*W)).trans size
  rw [records,Fintype.card_sum,Fintype.card_prod] at v
  have le : Fintype.card X ≤ Fintype.card X * Fintype.card K :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  omega

/-- Lemma 10.5 at exponent 1/64, in a binary circuit model.
    The circuit only has to implement the local function on genuine
    tuples of alphabet symbols. A number assigned to each proof symbol
    fixes its ordinary binary code, padded with leading zeroes. -/
def FHY (p : Parameters) :=
  ∀ n T : ℕ, p.first ≤ n → (n:ℝ)^(-p.α) ≤ 1/(T:ℝ) → 1/(T:ℝ) ≤ 1/2 →
    16 ≤ T → 2 ≤ n → degree n p.A + 4 ≤ T →
    ∀ (S : Type) [Fintype S] [Nonempty S],
    (Fintype.card S:ℝ) ≤ (n:ℝ)^p.γ → Fintype.card S ≤ T^10 →
    T^4096 ≤ n →
    ∃ (D : Deck n p.A) (l : ℕ) (number : D.S ≃ Fin (Fintype.card D.S)),
      Fintype.card D.J ^64 ≤ n ∧ l^64 ≤ n ∧
      ∀ (X : Type) [Fintype X] [Nonempty X] (f : (X → S) → Prop),
        Fintype.card X ≤ n → Described n (Raw.standard S) f →
        ∃ V : Local D T f, ∀ i ρ, Nonempty (Raw.Gate l (Raw.encoding D number) (Raw.standard S) (V.dec i ρ))

theorem FHY.checked {p : Parameters} (external : FHY p) : Available p := by
  intro n T start small half ht hn dim S K _ _ _ _ bits hS sl kl large
  obtain ⟨D,l,number,hq,hl,make⟩ :=
    external n T start small half ht hn dim S hS sl large
  obtain ⟨cap,valid⟩ := (Raw.rank D number)
  have width := (Raw.standard_width S).trans sl
  have width' : Fintype.card (Fin (degree (Fintype.card S) 1 + 1)) ≤ T^10 := by
    rw [Fintype.card_fin]
    exact width
  have size := Raw.Recode.size (l:=l) ht sl kl width
  refine ⟨D,_,Raw.encoding D number,Raw.count ht large dim hq hl size,?_⟩
  intro X _ _ f h
  have desc := h _ (Raw.standard S) width'
  obtain ⟨V,B⟩ := make X f desc.arity desc
  exact ⟨V,fun i ρ => Raw.protect (Raw.Recode.convert bits (B i ρ).some).some cap valid⟩

#print axioms Described.arity
#print axioms Raw.count
#print axioms FHY.checked
#print axioms build
end
end FlowShop.Game.Projection.Bundle.Apply
