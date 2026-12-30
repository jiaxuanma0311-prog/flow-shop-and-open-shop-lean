import EliminateAlgorithm
import JointBridge
import SeedExistSize

namespace SharpFlow.Advice
namespace Eliminate
namespace Sampling
open FlowShop.CurrentPaths.Seed.Existence
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- One-hot encodings allow a different finite alphabet for each prime.
Only the basic operation exponent changes. -/
def encodeMap (m : X → Y) : Bits :=
  List.ofFn (fun j : Fin (Fintype.card (X × Y)) =>
    let p := (Fintype.equivFin (X × Y)).symm j
    decide (m p.1 = p.2))

theorem map_width (m : X → Y) :
    (encodeMap m).length = Fintype.card X * Fintype.card Y := by
  simp [encodeMap,Fintype.card_prod]

theorem inject : Function.Injective (encodeMap (X:=X) (Y:=Y)) := by
  intro f g eq
  funext x
  let i := Fintype.equivFin (X × Y) (x,f x)
  have k := congrArg (fun t : Bits => atBit t i.val) eq
  have hi : i.val < Fintype.card X * Fintype.card Y := by rw [← Fintype.card_prod]; exact i.isLt
  simp [encodeMap,atBit,hi] at k
  simp [i] at k
  exact k.symm

variable [Nonempty Y]
def decodeMap (w : Bits) : X → Y := Function.invFun (encodeMap (X:=X) (Y:=Y)) w

theorem decode_encode (m : X → Y) : decodeMap (encodeMap m) = m :=
  Function.leftInverse_invFun inject _

/-- Row i uses P = i+2.  The zero and one indices of the primality
search do not require dummy alphabet symbols. -/
structure Shape (i b : ℕ) where
  A : Type
  [finite : Fintype A]
  [inhabited : Nonempty A]
  W : ℕ
  alphabet : Fintype.card A ≤ (i+2)^b
  window : W < 2*(i+2)

attribute [instance] Shape.finite Shape.inhabited

namespace Shape
variable {i b : ℕ} (S : Shape i b)

abbrev Addr := Rows (i+2) b × Fin S.W
abbrev State (i : ℕ) := Fin ((i+2)^500)
instance state_inhabited (i : ℕ) : Nonempty (State i) := ⟨⟨0,by positivity⟩⟩

abbrev Field := (Option (State i)) ⊕ (Fin S.W × State i × S.A)
abbrev Desc := Description S.A S.W ((i+2)^500)

def bits := Fintype.card S.Addr * Fintype.card S.A
def proofBits := Fintype.card S.Field * Fintype.card (State i × Bool)

def table (x : Bits) (r : Rows (i+2) b) : ℕ → S.A :=
  extend (fun j : Fin S.W => decodeMap x (r,j))

def fields (d : S.Desc) : S.Field → State i × Bool
  | .inl none => (d.1,false)
  | .inl (some j) => (d.1,d.2.1 j)
  | .inr (k,j,a) => (d.2.2 k j a,false)

def witness (w : Bits) : S.Desc :=
  let f : S.Field → State i × Bool := decodeMap w
  ⟨(f (.inl none)).1,fun j => (f (.inl (some j))).2,
    fun k j a => (f (.inr (k,j,a))).1⟩

theorem all_witnesses (d : S.Desc) :
    ∃ w : Bits, w.length = S.proofBits ∧ S.witness w = d := by
  refine ⟨encodeMap (S.fields d),map_width _,?_⟩
  rw [witness,decode_encode]
  rfl

def goodTable (x : Bits) := FlowShop.CurrentPaths.Seed.good (S.table x)
  S.W ((i+2)^500) (1/((i+2:ℕ):ℝ)^110)

theorem exists_good : ∃ x : Bits, x.length = S.bits ∧ S.goodTable x := by
  obtain ⟨t,h,_⟩ := paper_table (by omega : 2 ≤ i+2) S.alphabet S.window
  let f : S.Addr → S.A := fun y => t y.1 y.2
  refine ⟨encodeMap f,map_width _,?_⟩
  have eq : S.table (encodeMap f) = fun r => extend (t r) := by
    funext r
    rw [table,decode_encode]
  rw [goodTable,eq]
  exact h

theorem bad_iff (x : Bits) :
    ¬ S.goodTable x ↔ ∃ w : Bits, w.length = S.proofBits ∧
      rejects (S.table x) (i+2) (S.witness w) := by
  rw [goodTable,certificate _ (by omega : 0 < i+2)]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨w,hw,rfl⟩ := S.all_witnesses d
    exact ⟨w,hw,hd⟩
  · rintro ⟨w,_,hw⟩
    exact ⟨_,hw⟩

set_option exponentiation.threshold 1800 in
theorem lengths :
    S.bits ≤ (i+2)^(2*b+1003) ∧ S.proofBits ≤ (i+2)^(b+1004) := by
  have P : 2 ≤ i+2 := by omega
  obtain ⟨_,ta,prog⟩ := advice_size P S.alphabet S.window
  constructor
  · simp only [bits,Addr,Fintype.card_prod,Fintype.card_fin]
    apply le_trans (Nat.mul_le_mul ta S.alphabet)
    calc
      _ ≤ ((i+2)^2*(i+2)^(b+1001))*(i+2)^b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left P 2))
      _ = _ := by rw [← pow_add,← pow_add,show 2+(b+1001)+b = 2*b+1003 by omega]
  · simp only [proofBits,Field,State,Fintype.card_sum,Fintype.card_option,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have aux : (i+2)^500 ≤ (i+2)^(b+501) := Nat.pow_le_pow_right (by omega) (by omega)
    have one : 1 ≤ (i+2)^500 := one_le_pow₀ (by omega)
    rw [← Nat.mul_assoc S.W]
    have front : (i+2)^500+1 + S.W*(i+2)^500*Fintype.card S.A ≤
        4*(i+2)^(b+501) := by omega
    apply le_trans (Nat.mul_le_mul_right _ front)
    have hmul (q y : ℕ) : 4*q*(y*2) = 8*(q*y) := by ring
    calc
      _ = 8*((i+2)^(b+501)*(i+2)^500) := hmul _ _
      _ ≤ (i+2)^3*((i+2)^(b+501)*(i+2)^500) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left P 3)
      _ = _ := by rw [← pow_add,← pow_add,show 3+(b+501+500) = b+1004 by omega]

end Shape
end
end Sampling

end Eliminate
end SharpFlow.Advice

