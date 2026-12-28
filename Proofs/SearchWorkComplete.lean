import SearchWorkTotal
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

variable {A : Runner} {r : Rates} {e d : ℕ}

/-- Pay every slot and every prefix request, including requests for
    tuples whose proposed advice is invalid. -/
def phaseCovered (A : Runner) (r : Rates) (Z : ℕ) (v : Net Port) (a b : ℕ) :=
  let F := encode v b
  let n := b+v.size
  let q := F.q a n 0
  r.slots q ≤ reserve r Z ∧
    (∀ i < A.slots q, r.width i ≤ reserve r Z) ∧
    ∀ k, r.row (F.q a n k) + r.decision (F.q a n k) ≤ reserve r Z

def covered (A : Runner) (r : Rates) (Z q : ℕ) :=
  let i := A.row q
  let T := A.table i
  r.row q + r.decision q ≤ reserve r Z ∧
    r.width i + r.cert i + r.verifier i ≤ reserve r Z ∧
    phaseCovered A r Z T.V T.a T.b ∧ phaseCovered A r Z (accept A i).out 0 T.a

theorem all_calls {m n : ℕ} (A : Runner) (r : Rates) (a b c : Cl n → Literal m) :
    covered A r (decide A a b c).visits (cnfLength a b c) := by
  let q := cnfLength a b c
  let i := A.row q
  obtain ⟨hq,_,hs,_,_⟩ := decision_radius A a b c
  obtain ⟨hi,_,_,left,right⟩ := sample_radius A i
  refine ⟨?_,?_,phase_calls A _ _ _ false (left.trans hs) r,
    phase_calls A _ _ _ true (right.trans hs) r⟩
  · apply le_trans _ (source_charge r hq)
    unfold Rates.all
    omega
  · apply le_trans _ (source_charge r (hi.trans hs))
    simp only [Rates.all,i,q]
    omega

/-- This is the sample-construction part alone, excluding evaluation
    of the final decision net on the original query. -/
theorem sample_subpower (s : A.Spec) (H : SourceBounds A d) (rates : r.Poly e)
    (k : ℕ) :
    ∃ q₀, ∀ q, q₀ ≤ q → (invoice r (sample A (A.row q)).visits)^k ≤ q := by
  obtain ⟨c,row⟩ := H.row
  obtain ⟨t,ht⟩ := poly_time (poly_sample Moderate.var d) e
  let l := fun j : ℕ => ((j+1)+2)*d
  let p := fun j : ℕ => nextLog (degree d) (nextLog (degree d) ((j+2)^c))+1
  have ml : Moderate l :=
    ((Moderate.var.add (Moderate.const 1)).add (Moderate.const 2)).mul (Moderate.const d)
  have base : Moderate (fun j => (j+2)^c) := ⟨c,fun _ => le_rfl⟩
  have mp : Moderate p :=
    ((base.next (degree d)).next (degree d)).add (Moderate.const 1)
  obtain ⟨j₀,h⟩ := (((ml.add mp).add (Moderate.const 2)).mul
    (Moderate.const (t*k))).negligible
  refine ⟨2^(2^j₀),fun q hq => ?_⟩
  obtain ⟨j,hj,hlo,hhi⟩ := dyadic_max q j₀ hq
  have a : A.row q ≤ 2^(l j) := by
    apply ((A.fits q q le_rfl).le.trans (H.slots _ q hhi.le)).trans
    unfold l
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    have := exponent_add_two (j+1)
    omega
  have g : A.totalCharge s (A.row q) ≤ 2^(p j) :=
    Runner.total_bound s H.budget (row q j hhi)
  let B := 2^(l j+p j)
  have small : A.row q ≤ B :=
    a.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have tiny : A.totalCharge s (A.row q) ≤ B :=
    g.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have paid := (invoice_bound rates (sample_limit H s _ small tiny)).trans (ht B)
  have add : B+2 ≤ 2^(l j+p j+2) := by
    unfold B
    have := exponent_add_two (l j+p j)
    omega
  apply (Nat.pow_le_pow_left paid k).trans
  rw [← Nat.pow_mul]
  apply (Nat.pow_le_pow_left add _).trans
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (h j hj)).trans hlo

/-- One executable CNF procedure, a uniform bill, full generator coverage
    and validity of the extracted table, at all input lengths. -/
theorem complete (s : A.Spec) (H : SourceBounds A d) (rates : r.Poly e) :
    (∀ i, A.valid i (sample A i).out) ∧
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (invoice r (sample A (A.row q)).visits)^k ≤ q) ∧
    ∃ k : ℕ, ∀ m n : ℕ, ∀ a b c : Cl n → Literal m,
      ((decide A a b c).out = true ↔ Satisfiable a b c) ∧
      covered A r (decide A a b c).visits (cnfLength a b c) ∧
      invoice r (decide A a b c).visits ≤ (m+n+2)^k := by
  obtain ⟨k,hk⟩ := polynomial s H rates
  exact ⟨sample_ok A s,sample_subpower s H rates,k,fun m n a b c =>
    ⟨(hk m n a b c).1,all_calls A r a b c,(hk m n a b c).2⟩⟩

/-- Concrete convention when each individual source call takes at most
    (x+2)^f steps. The exponent need not be the gate exponent. -/
def ratesFor (f : ℕ) : Rates :=
  let t := fun j : ℕ => (j+2)^f
  ⟨t,t,t,t,t,t⟩

theorem ratesFor_poly (f : ℕ) : (ratesFor f).Poly (f+3) := by
  intro x
  have h := Nat.mul_le_mul_left ((x+2)^f)
    (Nat.pow_le_pow_left (by omega : 2 ≤ x+2) 3)
  simp only [ratesFor,Rates.all,Nat.pow_add]
  omega

theorem charged (s : A.Spec) (H : SourceBounds A d) (f : ℕ) :
    ∃ k : ℕ, ∀ m n : ℕ, ∀ a b c : Cl n → Literal m,
      ((decide A a b c).out = true ↔ Satisfiable a b c) ∧
      covered A (ratesFor f) (decide A a b c).visits (cnfLength a b c) ∧
      invoice (ratesFor f) (decide A a b c).visits ≤ (m+n+2)^k :=
  (complete s H (ratesFor_poly f)).2.2

#print axioms complete
#print axioms charged

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

