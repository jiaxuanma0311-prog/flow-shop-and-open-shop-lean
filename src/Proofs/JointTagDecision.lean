import JointTagCost
import JointLiterature
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
open Closing Closing.FromSAT FlowShop.Game.Projection.Bundle.Apply Traversal
noncomputable section
set_option maxHeartbeats 490000
set_option maxRecDepth 3000
variable {S : Format} {C : ℕ → Net Port} {action : Bits → Bool} {p : Parameters}
  {a z d L k r : ℕ} {A : Algorithm} {j : Scale}

def Evaluates (C : ℕ → Net Port) (action : Bits → Bool) :=
  ∀ x : Bits, (C x.length).run (read [] x) = action x

/-- Acceptance of the table means that no certificate of the prescribed
width makes the checker output true. -/
def Accepts (S : Format) (action : Bits → Bool) (i : ℕ) (x : Bits) :=
  x.length = S.tables i ∧
    ¬ ∃ y : Bits, y.length = S.proofs i ∧ action (word true i x y) = true

theorem accepts (ok : Evaluates C action) (i : ℕ) (x : Bits) :
    (S.runner C).valid i x ↔ Accepts S action i x := by
  rw [Runner.valid_iff]
  apply and_congr_right
  intro hx
  apply not_congr
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  change x.length = S.tables i at hx
  change y.length = S.proofs i at hy
  change (atWidth C true i (S.tables i) (S.proofs i)).run (read x y) = true ↔ _
  rw [←hx,←hy,run,ok]

/-- Only a correct instance and its literal threshold comparison are
needed on admitted inputs. Neither SAT answers nor search circuits are
part of the interface. -/
def Matches (p : Parameters) (a z d L : ℕ) (A : Algorithm)
    (S : Format) (action : Bits → Bool) :=
  ∀ (F : Formula) (x v : Bits) (k : ℕ) (t : Bits),
    let q := (F.input x v k).length
    Accepts S action (Prime.row q) t →
    ∃ c : Call, Closing.Valid (cutoff p a z L) L a (FlowShop.Game.Projection.Bundle.Apply.overhead a p.A) z d F x v k c ∧
      action (word false q [] (F.input x v k ++ t)) = c.reply d A

theorem spec (ok : Evaluates C action) (exist : ∀ i, ∃ x, Accepts S action i x)
    (fit : Fits 501 100 d) (quality : Guarantees A j L 1 (Den p a z d))
    (sim : Matches p a z d L A S action) :
    (S.runner C).Spec := by
  refine ⟨fun i => (exist i).imp fun _ h => (accepts ok _ _).mpr h,?_⟩
  intro F x v k t good
  let q := (F.input x v k).length
  have ht := (accepts ok _ _).mp good
  change Accepts S action (Prime.Search.rowIndex q) t at ht
  have len : (F.input x v k ++ t).length = q + S.tables (Prime.Search.rowIndex q) := by
    rw [List.length_append,ht.1]
  rw [(Prime.Search.query q).2.1] at ht
  obtain ⟨c,hc,hit⟩ := sim F x v k t ht
  change (atWidth C false q 0 (q+S.tables (Prime.Search.rowIndex q))).run
    (read [] (F.input x v k ++ t)) = true ↔ _
  have wired := run C false q [] (F.input x v k ++ t)
  rw [len,ok,hit] at wired
  rw [←show ([] : Bits).length = 0 from rfl,wired]
  exact ((hc.1.run fit.1 quality).reply).correct

end
end SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
