import RouteGrid
import RouteByLength

namespace SharpFlow.Advice.Eliminate
open FlowShop.Game
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 550000

/-- Data supplied to the numerical implementation. The coefficient and
    path accessors still have to be realized from a uniform input codec. -/
structure MatrixInput where
  n : ℕ
  P : ℕ
  tape : ℕ
  width : ℕ
  A : Type
  K : Type
  [field : Field K]
  [dec : DecidableEq K]
  data : Indexed A K
  valid : data.Valid n P

attribute [instance] MatrixInput.field MatrixInput.dec

namespace MatrixInput

def cost (m : MatrixInput) := m.data.trace m.valid m.tape m.width

def query (m : MatrixInput) (d : ℕ) := m.data.query m.valid 1 d

def numeric (m : MatrixInput) := m.data.grid m.valid

end MatrixInput

namespace MatrixPlan
variable {cutoff L a h z d k cost : ℕ} {F : Formula} {x v : Bits} {result : Algorithm → Bool}

/-- Every query using the scheduling reduction can use array elimination
    and insertion sort, with the very same charge as its mathematical
    plan. The two exceptional branches require no matrix. -/
theorem numeric (r : MatrixPlan cutoff L a h z d F x v k result cost) :
    (cost = 0 ∧ ((F.input x v k).length ≤ cutoff ∨ result = fun _ => false)) ∨
    ∃ m : MatrixInput, m.P = Prime.row (F.input x v k).length + 2 ∧
      m.query d = result ∧ m.cost = cost ∧
      m.cost ≤ ((F.input x v k).length+2)^degree h z := by
  have bound := r.bound
  cases r with
  | small short => exact .inl ⟨rfl,.inl short⟩
  | illegal => exact .inl ⟨rfl,.inr rfl⟩
  | matrix g prime p legal inner outer si so large threshold R ki ui entropy =>
    let num : MatrixInput := {
      n := g.jobs p legal _ WalkPort WalkPort
      P := _
      tape := Fintype.card g.Tape
      width := Fintype.card g.Readout
      A := Slot (g.enc p legal).o
      K := ZMod _
      data := g.wired p legal inner outer R.family
      valid := (g.wired_ok p legal inner outer R.family).valid }
    have c : num.cost = g.charge p legal inner outer R.family :=
      g.trace_charge p legal inner outer R.family
    exact .inr ⟨num,prime,g.query_agrees p legal inner outer R.family 1 d,c,c.le.trans bound⟩

end MatrixPlan
end
end SharpFlow.Advice.Eliminate
#print axioms SharpFlow.Advice.Eliminate.MatrixPlan.numeric
