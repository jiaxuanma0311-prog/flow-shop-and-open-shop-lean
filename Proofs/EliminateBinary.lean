import EliminateAdder
namespace SharpFlow.Advice.Eliminate.Sampling.Build
open scoped Classical
noncomputable section
variable {R : Type} {p q : Set (R → Bool)} {n m : ℕ}

variable {x y : R → ℕ} {l : ℕ} {f g : R → Bool}

def sumCost (l n k : ℕ) := k*(l*addCost l n)

theorem sumBlock {I : Type} (s : Finset I) (X : I → R → ℕ)
    (hp : Fixed p) (h : ∀ i, Word p l n (X i))
    (next : ∀ q ⊇ p, Word q l 0 (fun r => ∑ i ∈ s, X i r) → Can q m g) :
    Can p (sumCost l n s.card + m) g := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.card_empty,sumCost,zero_mul,zero_add]
    apply next p (by rfl)
    simpa using constWord (l:=l) hp 0
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,sumCost,Nat.succ_mul,add_assoc]
    apply ih
    intro q pq hq
    apply (add (hp.weaken pq) ((h i).weaken pq) (hq.up (Nat.zero_le n))).share
    intro t qt ht
    apply next t (pq.trans qt)
    simpa only [Finset.sum_insert hi] using ht

theorem wordSum {I : Type} [Fintype I] (X : I → R → ℕ)
    (hp : Fixed p) (h : ∀ i, Word p l n (X i)) :
    Word p l (sumCost l n (Fintype.card I)) (fun r => ∑ i, X i r) := by
  intro k hk
  exact sumBlock Finset.univ X hp h (m:=0) (fun _ _ w => w k hk)

theorem twice (hp : Fixed p) (h : Word p l 0 x) :
    Word p l 0 (fun r => x r * 2) := by
  intro i hi
  cases i with
  | zero =>
    apply (free (hp false)).eq
    intro r
    simp [Nat.testBit_zero]
  | succ i =>
    apply (h i (by omega)).eq
    intro r
    rw [Nat.testBit_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]

def mulCost (l n b : ℕ) := b*(l*addCost l n)

theorem mulBlock (hp : Fixed p) (h : Word p l n x)
    (b t : ℕ) (small : t < 2^b)
    (next : ∀ q ⊇ p, Word q l 0 (fun r => x r * t) → Can q m g) :
    Can p (mulCost l n b + m) g := by
  induction b generalizing t m with
  | zero =>
    have ht : t = 0 := by simpa using small
    subst t
    simp only [mulCost,zero_mul,zero_add]
    apply next p (by rfl)
    simpa using constWord (l:=l) hp 0
  | succ b ih =>
    rw [mulCost,Nat.succ_mul,add_assoc]
    apply ih (t / 2) (by rw [pow_succ] at small;omega)
    intro q pq hq
    have tw := twice (hp.weaken pq) hq
    have prod : Word q l (addCost l n) (fun r => x r * t) := by
      by_cases u : t%2 = 0
      · apply (tw.up (Nat.zero_le _)).eq
        intro r
        rw [Nat.mul_assoc,show t / 2 * 2 = t by omega]
      · apply (add (hp.weaken pq) (tw.up (Nat.zero_le n)) (h.weaken pq)).eq
        intro r
        rw [Nat.mul_assoc,← Nat.mul_succ,show (t / 2 * 2).succ = t by omega]
    exact prod.share (fun k qk => next k (pq.trans qk))

theorem mulConst (hp : Fixed p) (h : Word p l n x)
    {t b : ℕ} (small : t < 2^b) :
    Word p l (mulCost l n b) (fun r => x r * t) :=
  fun k hk => mulBlock hp h b t small (m:=0) (fun _ _ w => w k hk)

def lex (x y : ℕ) (tie : Bool) := decide (x < y ∨ x = y ∧ tie = true)

theorem lex_step (x y : ℕ) (c : Bool) :
    lex (x/2) (y/2) (carry (!(x.testBit 0)) (y.testBit 0) c) = lex x y c := by
  by_cases ha : x%2 = 1 <;> by_cases hb : y%2 = 1 <;>
    cases c <;> apply Bool.eq_iff_iff.mpr <;>
      simp [lex,Nat.testBit_zero,ha,hb,carry] <;> omega

theorem lexCost (hx : Word p l n x) (hy : Word p l n y)
    (sx : ∀ r, x r < 2^l) (sy : ∀ r, y r < 2^l) (hf : Can p 0 f) :
    Can p (l*(4*n+12)) (fun r => lex (x r) (y r) (f r)) := by
  induction l generalizing p x y f with
  | zero =>
    simp only [zero_mul]
    apply hf.eq
    intro r
    have h : x r = 0 := by simpa using sx r
    have k : y r = 0 := by simpa using sy r
    simp [h,k,lex]
  | succ l ih =>
    have a := (hx 0 (by omega)).neg
    have b := hy 0 (by omega)
    have hc := ((a.conj b).disj ((a.disj b).conj hf)).up (show _ ≤ 4*n+12 by omega)
    rw [Nat.succ_mul,Nat.add_comm]
    apply hc.share
    intro q pq hq
    have shift (z : R → ℕ) (hz : Word p (l+1) n z) : Word q l n (fun r => z r / 2) := by
      intro j hj
      apply ((hz (j+1) (by omega)).weaken pq).eq
      exact fun _ => Nat.testBit_succ _ _
    have bound (a : ℕ) (h : a < 2^(l+1)) : a/2 < 2^l := by rw [pow_succ] at h; omega
    apply (ih (shift x hx) (shift y hy) (fun r => bound _ (sx r))
        (fun r => bound _ (sy r)) (free hq)).eq
    exact fun r => lex_step _ _ _

theorem ltCost (hp : Fixed p) (hx : Word p l n x) (hy : Word p l n y)
    (sx : ∀ r, x r < 2^l) (sy : ∀ r, y r < 2^l) :
    Can p (l*(4*n+12)) (fun r => decide (x r < y r)) := by
  apply (lexCost hx hy sx sy (free (hp false))).eq
  simp [lex]


end
end SharpFlow.Advice.Eliminate.Sampling.Build
