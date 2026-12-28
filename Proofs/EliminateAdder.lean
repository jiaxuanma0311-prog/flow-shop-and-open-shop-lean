import EliminateWires
namespace SharpFlow.Advice.Eliminate.Sampling.Build
open scoped Classical
noncomputable section
variable {R : Type} {p q : Set (R → Bool)} {n m : ℕ}

variable {x y : R → ℕ} {l : ℕ} {f g : R → Bool}

def Word (p : Set (R → Bool)) (l n : ℕ) (x : R → ℕ) :=
  ∀ i < l, Can p n (fun r => (x r).testBit i)

theorem Word.up (h : Word p l n x) (le : n ≤ m) : Word p l m x :=
  fun i hi => (h i hi).up le

theorem Word.weaken (h : Word p l n x) (le : p ⊆ q) : Word q l n x :=
  fun i hi => (h i hi).weaken le

theorem Word.eq (h : Word p l n x) (u : ∀ r, x r = y r) : Word p l n y := by
  rwa [← funext u]

theorem constWord (hp : Fixed p) (v : ℕ) : Word p l 0 (fun _ => v) :=
  fun i _ => free (hp (v.testBit i))

theorem Word.share (h : Word p l n x)
    (next : ∀ q ⊇ p, Word q l 0 x → Can q m f) :
    Can p (l*n + m) f := by
  have k := shareAll (a:=fun i : Fin l => fun r => (x r).testBit i)
    (fun i => h _ i.isLt) (fun q pq hq => next q pq (fun i hi => free (hq ⟨i,hi⟩)))
  rwa [Fintype.card_fin] at k

theorem Word.batch {I : Type} [Fintype I] {X : I → R → ℕ}
    (h : ∀ i, Word p l n (X i))
    (next : ∀ q ⊇ p, (∀ i, Word q l 0 (X i)) → Can q m f) :
    Can p ((Fintype.card I*l)*n + m) f := by
  have k := shareAll (a:=fun t : I × Fin l => fun r => (X t.1 r).testBit t.2)
    (fun t => h _ _ t.2.isLt)
    (fun q pq hq => next q pq (fun i j hj => free (hq (i,⟨j,hj⟩))))
  rwa [Fintype.card_prod,Fintype.card_fin] at k

theorem Can.xor (h : Can p n f) (j : Can p m g) :
    Can p (2*n+2*m+8) (fun r => f r ^^ g r) := by
  apply ((h.disj j).conj (h.conj j).neg).up (by omega) |>.eq
  intro r
  cases f r <;> cases g r <;> rfl

def carry (a b c : Bool) := (a && b) || ((a || b) && c)
theorem carry_decomp (a b : ℕ) (c : Bool) :
    (a+b+c.toNat)/2 = a/2+b/2+(carry (a.testBit 0) (b.testBit 0) c).toNat := by
  by_cases ha : a%2 = 1 <;> by_cases hb : b%2 = 1 <;>
    cases c <;> simp [Nat.testBit_zero,ha,hb,carry,Bool.toNat] <;> omega

theorem low_decomp (a b : ℕ) (c : Bool) :
    (a.testBit 0 ^^ b.testBit 0 ^^ c) = (a+b+c.toNat).testBit 0 := by
  by_cases ha : a%2 = 1 <;> by_cases hb : b%2 = 1 <;>
    cases c <;> apply Bool.eq_iff_iff.mpr <;>
      simp [Nat.testBit_zero,ha,hb,Bool.toNat] <;> omega

def addCost (l n : ℕ) := (l+1)*(10*n+32)

theorem addAux (hx : Word p l n x) (hy : Word p l n y) (hf : Can p 0 f) :
    Word p l (addCost l n) (fun r => x r + y r + (f r).toNat) := by
  induction l generalizing p x y f with
  | zero => intro i hi;omega
  | succ l ih =>
    intro i hi
    have a := hx 0 (by omega)
    have b := hy 0 (by omega)
    cases i with
    | zero =>
      apply (((a.xor b).xor hf).up (by unfold addCost;rw [Nat.succ_mul (l+1)];omega)).eq
      exact fun r => low_decomp _ _ _
    | succ i =>
      let c := fun r => carry ((x r).testBit 0) ((y r).testBit 0) (f r)
      have hc : Can p (4*n+10) c :=
        ((a.conj b).disj ((a.disj b).conj hf)).up (by omega)
      have hc' : Can p (4*n+10 + addCost l n)
          (fun r => (x r / 2 + y r / 2 + (c r).toNat).testBit i) := by
        apply hc.share
        intro q pq hq
        have shift (z : R → ℕ) (hz : Word p (l+1) n z) : Word q l n (fun r => z r / 2) := by
          intro j hj
          apply ((hz (j+1) (by omega)).weaken pq).eq
          exact fun _ => Nat.testBit_succ _ _
        exact ih (shift x hx) (shift y hy) (free hq) i (by omega)
      apply (hc'.up (by unfold addCost; rw [Nat.succ_mul (l+1)];omega)).eq
      intro r
      rw [Nat.testBit_succ,carry_decomp]
 

theorem add (hp : Fixed p) (hx : Word p l n x) (hy : Word p l n y) :
    Word p l (addCost l n) (fun r => x r + y r) :=
  (addAux hx hy (free (hp false))).eq (by intro;simp)


end
end SharpFlow.Advice.Eliminate.Sampling.Build
