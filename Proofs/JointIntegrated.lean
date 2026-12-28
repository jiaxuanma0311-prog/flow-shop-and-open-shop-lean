import JointPacked
import GapGameTrackBoundsSplit
namespace SharpFlow.Advice.Eliminate.Wiring
open Closing Closing.Codec Sampling.Flexible Sampling.Flexible.Tagged
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 3500
variable {B : ℕ} {large : ℕ → Reader.Parsed → Bool} {C : ℕ → Net Port} {r : ℕ}

def circuitInput (B : ℕ) (large : ℕ → Reader.Parsed → Bool) :=
  dispatch format CheckWork.run (checkedLookup B large)

def Succeeds (B : ℕ) (large : ℕ → Reader.Parsed → Bool) :=
  ∀ b : Reader.Parsed,
    let u := b.view
    let q := (u.F.input u.x u.v u.k).length
    B < q → ValidTable format CheckWork.run (Prime.row q) u.w →
    (large (Prime.row q) b = true ↔
      ∃ y : Bits, y.length = u.k ∧ u.F.sat u.x (u.v++y) = true)

theorem agreed (h : Succeeds B large)
    (F : Formula) (x v : Bits) (k : ℕ) (t : Bits)
    (ht : ValidTable format CheckWork.run (Prime.row (F.input x v k).length) t) :
    let q := (F.input x v k).length
    circuitInput B large (word false q [] (F.input x v k ++ t)) = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true := by
  intro q
  unfold circuitInput
  rw [dispatch_solve (i:=q) rfl ht.1,checked_on_request]
  obtain ⟨b,read,eq,_⟩ := unpack F x v t k
  simp only [lookup,read]
  by_cases short : q ≤ B
  · rw [if_pos short,eq]
    simp only [brute,List.any_eq_true,allBits_mem]
  have go := h b
  dsimp only at go
  rw [eq] at go
  rw [if_neg short,(Prime.Search.query q).2.1]
  exact go (lt_of_not_ge short) ht

theorem instance_spec (ok : Evaluates C (circuitInput B large)) (h : Succeeds B large) :
    (format.runner C).Spec := by
  constructor
  · intro i
    obtain ⟨x,hx⟩ := exists_table i
    exact ⟨x,(accepts ok _ _).mpr (cases_iff.mpr hx)⟩
  intro F x v k t good
  let q := (F.input x v k).length
  have ht := (accepts ok _ _).mp good
  change Accepts format (circuitInput B large) (Prime.Search.rowIndex q) t at ht
  have len : (F.input x v k ++ t).length = q + format.tables (Prime.Search.rowIndex q) := by
    rw [List.length_append,ht.1]
  rw [(Prime.Search.query q).2.1] at ht
  change (atWidth C false q 0 (q+format.tables (Prime.Search.rowIndex q))).run
    (read [] (F.input x v k ++ t)) = true ↔ _
  have wired := Tagged.run C false q [] (F.input x v k ++ t)
  rw [len,ok] at wired
  rw [←show ([] : Bits).length = 0 from rfl,wired]
  exact agreed h F x v k t (cases_iff.mp ht)

def Covered (C : ℕ → Net Port) (time : ℕ → ℕ) :=
  let A := format.runner C
  let r := prices format time
  (∀ i, ValidTable format CheckWork.run i (Work.sample A i).out) ∧
  (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (Work.invoice r (Work.sample A (A.row q)).visits)^k ≤ q) ∧
  ∃ k : ℕ, ∀ m n : ℕ, ∀ a b c : Cl n → Literal m,
    ((Work.decide A a b c).out = true ↔ Satisfiable a b c) ∧
    Work.covered A r (Work.decide A a b c).visits (cnfLength a b c) ∧
    Work.invoice r (Work.decide A a b c).visits ≤ (m+n+2)^k

theorem two_searches (ok : Evaluates C (circuitInput B large)) (h : Succeeds B large)
    (size : ∀ n, (C n).size ≤ (n+2)^r)
    {time : ℕ → ℕ} (ht : CheckWork.Small time) : Covered C time := by
  obtain ⟨_,e⟩ := prices_small available_bits ht
  obtain ⟨v,rest⟩ := Work.complete (instance_spec ok h)
    (specialised_bounds available_bits size) e
  exact ⟨fun i => cases_iff.mp ((accepts ok _ _).mp (v i)),rest⟩
end
end SharpFlow.Advice.Eliminate.Wiring
