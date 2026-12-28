import GapGameClosingExact
namespace SharpFlow.Advice.Eliminate.Closing
open Traversal
open FlowShop.Game.Projection (Bundle)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {a h z L d : ℕ} {B H : ℝ} {C : Context a h z B H}

/-- The premises on a numerical implementation are independent of
    any guarantee about schedules. It receives the full coded stream
    and must write the two integers on the output tracks. -/
def Executes (choose : ∀ r, Recipe C L r) (d : ℕ)
    (M : Machine) (c : ℕ) (A : Algorithm) :=
  ∀ r : Request, M.outputs r.q r.bits.length ((r.q+2)^c) r.bits
    (Call.operands d A (choose r).call)

def Lower (C : Context a h z B H) (d : ℕ) :=
  0 < factor h z d ∧
  (∀ q, ∃ w : Bits, Admissible q w) ∧
  (∀ L : ℕ, Nonempty (∀ r, Recipe C L r)) ∧
  ∀ L : ℕ, ∀ choose : ∀ r, Recipe C L r,
    (∀ r : Request, (choose r).call.scalar ≤ (choose r).call.charge ∧
      (choose r).call.charge ≤ (r.q+2)^MatrixPlan.degree h z) ∧
    ∀ (A : Algorithm) (j : Scale), Guarantees A j L 1 (factor h z d) →
      (∀ r : Request, (choose r).call.reply d A = true ↔
        ∃ w : Bits, w.length = r.k ∧ r.F.sat r.x (r.v++w) = true) ∧
      ∀ (M : Machine) (c : ℕ), Executes choose d M c A → M.Result c

theorem Context.lower (C : Context a h z B H) : ∃ d, Lower C d := by
  obtain ⟨d,fit⟩ := denominator_exists B H
  have hd : 6 ≤ d := fit.1
  refine ⟨d,positive_denominator _ _ _ _ (by omega),?_,?_,?_⟩
  · intro q
    obtain ⟨w,len,cleared⟩ := one_table q
    exact ⟨w,(admit_iff _ _).mpr ⟨len,cleared⟩⟩
  · exact fun L => ⟨fun r => (recipe C L r).some⟩
  intro L choose
  let s : Selector C L d := ⟨fun r => (choose r).call,fun r => (choose r).checked fit⟩
  refine ⟨s.bill,?_⟩
  intro A j quality
  refine ⟨fun r => (((s.checked r).1.run hd quality).reply).correct,?_⟩
  exact fun M c sim => Machine.Realizes.result (s:=s) (M:=M) (c:=c) sim fit quality

theorem main {a h z : ℕ} {B : ℝ}
    (ha : 225 ≤ a) (ex : 25+8*a ≤ 6*h) (hz : 1024*a ≤ z)
    (decoder : Bundle.LocalChecks a h)
    (ds : ∀ M : Bundle, M.game.RepetitionAt z) (graphs : GraphTheorem)
    (start : ℕ) (potential : ∀ i, start ≤ i+2 → PotentialAt i B) :
    ∃ d : ℕ, Lower (context ha ex hz decoder ds graphs start potential) d :=
  (context ha ex hz decoder ds graphs start potential).lower

#print axioms main
end
end SharpFlow.Advice.Eliminate.Closing
