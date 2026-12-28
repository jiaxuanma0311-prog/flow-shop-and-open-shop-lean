import GapGameApplyList
import JointExternalLocal

namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
set_option exponentiation.threshold 4200
variable {M : Bundle} {T u a n A : ℕ} {p : Parameters}

def bit {q : ℕ} (b : Bool) : ZMod q := if b then 1 else 0
theorem distinguish {q : ℕ} [Fact q.Prime] : Function.Injective (bit (q:=q)) := by
  intro x y
  cases x <;> cases y <;> simp [bit]

def digits {q d : ℕ} [Fact q.Prime] {S : Type} (bin : S ↪ (Fin (d+1) → Bool)) :
    S ↪ (Fin (d+1) → ZMod q) where
  toFun s i := bit (bin s i)
  inj' := by
    intro s t h
    exact bin.injective (funext fun i => distinguish (congrFun h i))

/-- The external code has logarithmic width. A single bit in a
    field coordinate suffices. The interpolation and root estimates
    require d+4 ≤ u^4, not a constant number of digits. -/
def degree (n A : ℕ) := (n^A).log2
def minimum (p : Parameters) (a : ℕ) :=
  max 16 (max p.first (8*exponent a p.A + 4))

theorem step_size (hu : minimum p a ≤ u) :
    degree (length (u^8) a) p.A + 4 ≤ u^4 := by
  have h₁ : 16 ≤ u := (le_max_left _ _).trans hu
  have h₂ : 8*exponent a p.A + 4 ≤ u := (le_max_right _ _).trans
    ((le_max_right _ _).trans hu)
  let m := exponent a p.A
  have pos : 0 < u := by omega
  have c : (length (u^8) a)^p.A = u^(8*m) := by
    unfold length m exponent
    rw [pow_mul u 8,pow_mul (u^8) (30*a)]
  have h : (u^(8*m)).log2 ≤ u*(8*m) := by
    have le : u^(8*m) ≤ 2^(u*(8*m)) := by
      rw [pow_mul 2]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le (by positivity)).trans le)
  rw [degree,c]
  have sc : u^2 ≤ u^4 := Nat.pow_le_pow_right pos (by decide)
  have ht : 8*m+4 ≤ u := h₂
  nlinarith [Nat.mul_le_mul_left u ht]

theorem available (hu : minimum p a ≤ u) :
    16 ≤ u ∧ 16 ≤ u^8 ∧ p.first ≤ u^8 := by
  have h₁ : 16 ≤ u := (le_max_left _ _).trans hu
  have h₂ : p.first ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu' : u ≤ u^8 := Nat.le_self_pow (by decide) _
  exact ⟨h₁,h₁.trans hu',h₂.trans hu'⟩

/-- A single Boolean local computation. The terminals explicitly
    represent the proof symbols and the non-rejecting answer. -/
structure Chip {S J K U : Type} {d : ℕ} (l : ℕ)
    (input : U ↪ (Fin (d+1) → Bool)) (answer : S ↪ (K → Bool))
    (g : (J → U) → Option S) where
  net : Net (Fin l)
  yes : Fin l
  read : J → Fin (d+1) → Fin l
  write : K → Fin l
  sound : ∀ z, net.Accept yes z → ∃ row s, g row = some s ∧
    z ∘ write = answer s ∧ ∀ j, z ∘ read j = input (row j)
  complete : ∀ row s, g row = some s → ∃ z, net.Accept yes z ∧
    z ∘ write = answer s ∧ ∀ j, z ∘ read j = input (row j)

/-- The semantic dPCP package and its precise local-circuit interface
    are separate from all subsequent game transformations. -/
def Available (p : Parameters) :=
  ∀ n T : ℕ, p.first ≤ n → (n:ℝ)^(-p.α) ≤ 1/(T:ℝ) → 1/(T:ℝ) ≤ 1/2 →
    16 ≤ T → 2 ≤ n → degree n p.A + 4 ≤ T →
    ∀ (S K : Type) [Fintype S] [Nonempty S] [Fintype K] [Nonempty K] (bits : S ↪ (K → Bool)),
    (Fintype.card S:ℝ) ≤ (n:ℝ)^p.γ → Fintype.card S ≤ T^10 →
    Fintype.card K ≤ T^10 → T^4096 ≤ n →
    ∃ (D : Deck n p.A) (l : ℕ) (input : D.S ↪ (Fin (degree n p.A+1) → Bool)),
      l^32 ≤ n ∧ ∀ (X : Type) [Fintype X] [Nonempty X] (f : (X → S) → Prop),
        (∀ (C : Type) [Fintype C] [Nonempty C] (code : S ↪ (C → Bool)),
          Fintype.card C ≤ T^10 → Described n code f) →
        ∃ V : Local D T f, ∀ i ρ, Nonempty (Chip l input bits (V.dec i ρ))

namespace Tight
variable (P : Tight M T a)
def augmented : M.S × Bool ↪ (Option P.J → Bool) where
  toFun s j := match j with
    | none => s.2
    | some i => P.net.bits s.1 i
  inj' := by
    intro x y e
    exact Prod.ext (P.net.bits.injective (funext fun i => congrFun e (some i))) (congrFun e none)

theorem use (ok : p.Fits a) (ht : 16 ≤ T) (start : p.first ≤ T) (cov : Covered M)
    (dim : degree (length T a) p.A + 4 ≤ T) (provide : Available p) :
    ∃ (D : Deck (length T a) p.A) (l : ℕ)
      (input : D.S ↪ (Fin (degree (length T a) p.A+1) → Bool)) (L : Checks P D),
      l ≤ T^(a-3) ∧ ∀ x i ρ, Nonempty (Chip l input P.augmented ((L x).dec i ρ)) := by
  obtain ⟨beginning,small,half,ab,_⟩ := domain ok ht start P
  have pos : 2 ≤ length T a := le_trans (by omega : 2 ≤ T)
    (Nat.le_self_pow (by have := ok.1;omega) _)
  have pin : Fintype.card (Option P.J) ≤ T^10 := by
    rw [Fintype.card_option,pow_succ]
    have e : 1 ≤ T^9 := Nat.pow_pos (by omega)
    exact le_trans (by have := P.pins;omega) (Nat.mul_le_mul_left _ ht)
  obtain ⟨D,l,input,lc,build⟩ := provide _ _ beginning small half ht pos dim
    (M.S × Bool) _ P.augmented ab (P.alphabet (by omega)) pin
    (Nat.pow_le_pow_right (by omega) (by have := ok.1; omega))
  have localAt (x : M.X) :
      ∃ V : Local D T (P.checks x), ∀ i ρ, Nonempty (Chip l input P.augmented (V.dec i ρ)) := by
    letI : Nonempty (P.Position x) := ⟨(cov x).some,P.net.o⟩
    exact build _ (P.checks x) (fun _ _ _ code hc => P.description x ht ok.1 code hc)
  choose L yes using localAt
  exact ⟨D,l,input,L,shrink ok.1 ht lc,yes⟩

#print axioms use
end Tight
end
end FlowShop.Game.Projection.Bundle.Apply
