import GapGameApplyInvariant

namespace FlowShop.Game.Projection.Bundle.Apply
open Classical SharpFlow.Advice.Eliminate.Sampling.Build
noncomputable section
section
variable {W : Type} {p : Set (W → Bool)} {n m : ℕ} {f g : W → Bool}

theorem matchBit (hf : Can p n f) (hg : Can p m g) :
    Can p (2*n+2*m+9) (fun w => decide (f w = g w)) := by
  apply (hf.xor hg).neg.eq
  intro w
  cases f w <;> cases g w <;> rfl

theorem allSignals {I : Type} [Fintype I] (P : I → W → Prop) (base : Fixed p)
    (h : ∀ i, Can p n (fun w => decide (P i w))) :
    Can p (Fintype.card I * (n+4) + 1) (fun w => decide (∀ i, P i w)) := by
  refine (existsAll (fun i w => ¬ P i w) base (n:=n+1)
    (fun i => (h i).neg.eq (by intro w; simp))).neg.eq ?_
  intro w
  apply Bool.eq_iff_iff.mpr
  simp

theorem lookup {S K : Type} [Fintype S] [Fintype K]
    (bits : S ↪ (K → Bool)) (field : W → S) (out : S → Bool)
    (base : Fixed p)
    (h : ∀ i : K, Can p 0 (fun w => bits (field w) i)) :
    Can p (Fintype.card S * (Fintype.card K * 13 + 6)) (fun w => out (field w)) := by
  let pred (s : S) (w : W) := (∀ i, bits (field w) i = bits s i) ∧ out s = true
  have test (s : S) :
      Can p (Fintype.card K * 13 + 3) (fun w => decide (pred s w)) := by
    have eq := allSignals (fun i w => bits (field w) i = bits s i) base
      (fun i => (matchBit (h i) (free (base (bits s i)))).eq (by intro w; congr 1))
    refine (eq.conj (free (base (out s)))).eq ?_
    intro w
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,pred]
  apply (existsAll pred base (fun i => (test i).eq (by intro w; congr 1))).eq
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨s,hg,yes⟩
    rw [bits.injective (funext hg)]
    exact yes
  · exact fun h => ⟨_,fun _ => rfl,h⟩

end

namespace Tight
variable {M : Bundle} {T a : ℕ} (P : Tight M T a) (x : M.X) {K : Type} [Fintype K]
    (bits : M.S × Bool ↪ (K → Bool))

abbrev Terminal (K : Type) := Bool ⊕ (P.Position x × K)

def load (w : P.Word x) : P.Terminal x K → Bool
  | .inl b => b
  | .inr (p,i) => bits (w p) i

def wires : Set (P.Word x → Bool) := Set.range fun p => fun w => P.load x bits w p

omit [Fintype K] in
theorem fixed : Fixed (P.wires x bits) := fun b => ⟨.inl b,rfl⟩

theorem field {l : ℕ} (big : Fintype.card (M.S × Bool) * (Fintype.card K*13+6) ≤ l)
    (z : P.Position x) (f : M.S × Bool → Bool) :
    Can (P.wires x bits) l (fun w => f (w z)) :=
  (lookup bits (fun w : P.Word x => w z) f (P.fixed x bits)
    (fun i => free ⟨.inr (z,i),rfl⟩)).up big

variable {l : ℕ} (big : Fintype.card (M.S × Bool) * (Fintype.card K*13+6) ≤ l)
include big

theorem witness_bit (i : P.I) :
    Can (P.wires x bits) l (fun w => P.witness x w i) := by
  by_cases h : Nonempty (Old M x)
  · exact (P.field x bits big (h.some,i) Prod.snd).eq (fun w => by rw [witness,dif_pos h])
  · exact ((free (P.fixed x bits false)).up (Nat.zero_le l)).eq
      (fun w => by rw [witness,dif_neg h])

theorem output_bit (e : Old M x) (i : P.J) :
    Can (P.wires x bits) l (fun w => P.net.bits (P.underlying x w e) i) := by
  exact (P.field x bits big (e,P.net.o) (fun y => P.net.bits y.1 i)).eq
    (fun w => by rw [underlying,dif_pos e.property])

theorem slot (t : P.toCompact.Slots x) :
    Can (P.wires x bits) (6*l+13) (fun w => decide (P.toCompact.entry x t →
      P.toCompact.holds x (P.underlying x w) (P.witness x w) t)) := by
  by_cases ok : P.toCompact.entry x t
  · simp only [ok,true_implies]
    have h := P.witness_bit x bits big
    rcases t with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩)
    · exact (matchBit (h k) ((h i).conj (h j))).up (m:=6*l+13) (by omega) |>.eq (by intro w; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl)
    · exact (matchBit (h j) (h i).neg).up (m:=6*l+13) (by omega) |>.eq (by intro w; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl)
    · exact (matchBit (h j) (h i)).up (m:=6*l+13) (by omega) |>.eq (by intro w; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl)
    · exact (matchBit (h i) (free (P.fixed x bits true))).up (m:=6*l+13) (by omega) |>.eq (by intro w; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl)
    · exact (matchBit (h i) (free (P.fixed x bits false))).up (m:=6*l+13) (by omega) |>.eq (by intro w; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl)
    · exact (matchBit (h i) (P.output_bit x bits big e j)).up (m:=6*l+13) (by omega) |>.eq (by intro w; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; rfl)
  · simp only [ok,false_implies,decide_true]
    exact (free (P.fixed x bits true)).up (Nat.zero_le _)

theorem copies (z : P.Position x) :
    Can (P.wires x bits) (Fintype.card P.J * (4*l+13) + 1)
      (fun w => decide ((w z).1 = P.underlying x w z.1)) := by
  have test (i : P.J) := matchBit
    (P.field x bits big z (fun y => P.net.bits y.1 i)) (P.output_bit x bits big z.1 i)
  refine ((allSignals (fun i w => P.net.bits (w z).1 i = P.net.bits (P.underlying x w z.1) i)
    (P.fixed x bits) (fun i => (test i).eq (by intro w; congr 1))).up (by rw [show 2*l+2*l+9+4 = 4*l+13 by omega])).eq ?_
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => P.net.bits.injective (funext h),fun h => by rw [h]; simp⟩

theorem budget :
    Can (P.wires x bits)
       (Fintype.card (P.Position x)*(Fintype.card P.J*(4*l+13)+5)+1+
        (Fintype.card (P.toCompact.Slots x)*(6*l+17)+1)+2)
       (fun w => decide (P.checks x w)) := by
  have cp := allSignals (fun z w => (w z).1 = P.underlying x w z.1)
    (P.fixed x bits) (fun z => (P.copies x bits big z).eq (by intro w; congr 1))
  have st := allSignals (fun t w => P.toCompact.entry x t →
      P.toCompact.holds x (P.underlying x w) (P.witness x w) t)
    (P.fixed x bits) (fun i => (P.slot x bits big i).eq (by intro w; congr 1))
  exact (cp.conj st).eq (by intro w; apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,decide_eq_true_eq,checks])

end Tight
end
end FlowShop.Game.Projection.Bundle.Apply
