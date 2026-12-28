import EliminateBinary
namespace SharpFlow.Advice.Eliminate.Sampling.Build
open scoped Classical
noncomputable section
variable {R : Type} {p q : Set (R → Bool)} {n m : ℕ}

open FlowShop.CurrentPaths.Seed.Existence
variable {A J Q : Type} [Fintype A] [Fintype Q] [Fintype J]
variable {k l W : ℕ}

/-- One-hot indexed lookup into the complete preceding layer. -/
theorem index {key : R → Q} {bank : Q → R → ℕ} (hp : Fixed p)
    (h : ∀ y, Can p k (fun r => decide (key r = y)))
    (w : ∀ y, Word p l 0 (bank y)) :
    Word p l (Fintype.card Q*(k+5)) (fun r => bank (key r) r) := by
  intro i hi
  let P := fun y r => key r = y ∧ (bank y r).testBit i = true
  have u : ∀ y, Can p (k+2) (fun r => @decide (P y r) (Classical.propDecidable _)) := by
    intro y
    apply ((h y).conj (w y _ hi)).eq
    intro r
    apply Bool.eq_iff_iff.mpr
    simp [P]
  apply (existsAll P hp u).eq
  intro r
  apply Bool.eq_iff_iff.mpr
  simp [P]

theorem mask {f : R → Bool} {x : R → ℕ} (h : Can p k f) (w : Word p l n x) :
    Word p l (k+n+2) (fun r => if f r then x r else 0) := by
  intro i hi
  apply (h.conj (w i hi)).eq
  intro r
  cases hf : f r <;> simp [hf]

structure Instance (R A J Q : Type) where
  program : R → FlowShop.CurrentPaths.Seed.Program A Q
  start : R → Q
  row : R → J → ℕ → A

namespace Instance
variable (I : Instance R A J Q)
structure Wired (p : Set (R → Bool)) (k W : ℕ) : Prop where
  fixed : Fixed p
  init : ∀ q, Can p k (fun r => decide (I.start r = q))
  accept : ∀ q, Can p k (fun r => (I.program r).accept q)
  step : ∀ t < W, ∀ q a y, Can p k (fun r => decide ((I.program r).step t q a = y))
  symbol : ∀ t < W, ∀ j a, Can p k (fun r => decide (I.row r j t = a))

def value (j : Option J) (t : ℕ) (q : Q) (r : R) : ℕ :=
  match j with
  | none => ways (I.program r) t q
  | some z => runBit (I.program r) (I.row r z) t q

def active (j : Option J) (t : ℕ) (a : A) (r : R) : Bool :=
  match j with
  | none => true
  | some z => decide (I.row r z t = a)

omit [Fintype Q] [Fintype J] in
theorem base (j : Option J) (q : Q) (r : R) :
    I.value j 0 q r = if (I.program r).accept q then 1 else 0 := by
  cases j <;> rfl

omit [Fintype Q] [Fintype J] in
theorem next (j : Option J) (t : ℕ) (q : Q) (r : R) :
    I.value j (t+1) q r = ∑ a, if I.active j t a r then
      I.value j t ((I.program r).step t q a) r else 0 := by
  cases j with
  | none => simp [active,value,ways]
  | some z => simp [active,value,runBit]

def countCost (l k a b : ℕ) := sumCost l (k + b*(k+5) + 2) a
def matrixCost (l k a b t : ℕ) :=
  b*l*(k+0+2)+t*(b*l*countCost l k a b)

omit [Fintype J] in
theorem layer {g : R → Bool} (h : I.Wired p k W) (j : Option J)
    (t : ℕ) (le : t ≤ W)
    (next : ∀ u ⊇ p, (∀ q, Word u l 0 (I.value j t q)) → Can u m g) :
    Can p (matrixCost l k (Fintype.card A) (Fintype.card Q) t + m) g := by
  induction t generalizing m with
  | zero =>
    simp only [matrixCost,zero_mul,add_zero]
    have acc (q : Q) : Word p l (k+2) (I.value j 0 q) := by
      apply (mask (h.accept q) (constWord h.fixed 1)).eq
      exact fun r => (I.base j q r).symm
    exact Word.batch acc next
  | succ t ih =>
    rw [matrixCost,Nat.succ_mul,← Nat.add_assoc, Nat.add_assoc _ (_ * countCost _ _ _ _) m]
    apply ih (by omega)
    intro u pu old
    have fresh (q : Q) :
        Word u l (countCost l k (Fintype.card A) (Fintype.card Q)) (I.value j (t+1) q) := by
      have cell (a : A) : Word u l (k + Fintype.card Q*(k+5) + 2)
          (fun r => if I.active j t a r then
            I.value j t ((I.program r).step t q a) r else 0) := by
        have sel := index (key:=fun r => (I.program r).step t q a) (h.fixed.weaken pu)
          (fun y => (h.step t (by omega) q a y).weaken pu) old
        apply mask _ sel
        cases j with
        | none => exact (free (h.fixed.weaken pu true)).up (Nat.zero_le _)
        | some z => exact (h.symbol t (by omega) z a).weaken pu
      apply (wordSum _ (h.fixed.weaken pu) cell).eq
      exact fun r => (I.next j t q r).symm
    exact Word.batch fresh (fun v uv => next v (pu.trans uv))

def rowCost (l k a b t : ℕ) := matrixCost l k a b t + b*(k+5)

omit [Fintype J] in
theorem readout (h : I.Wired p k W) (j : Option J) (l : ℕ) :
    Word p l (rowCost l k (Fintype.card A) (Fintype.card Q) W)
      (fun r => I.value j W (I.start r) r) := by
  intro i hi
  apply I.layer (l:=l) h j W le_rfl
  intro q pq old
  exact index (key:=I.start) (h.fixed.weaken pq) (fun y => (h.init y).weaken pq) old i hi

theorem total (h : I.Wired p k W) (l : ℕ) :
    Word p l (sumCost l (rowCost l k (Fintype.card A) (Fintype.card Q) W) (Fintype.card J))
      (fun r => hits (I.row r) (I.program r) W (I.start r)) :=
  wordSum _ h.fixed (fun j => I.readout h (some j) l)

end Instance

end
end SharpFlow.Advice.Eliminate.Sampling.Build
