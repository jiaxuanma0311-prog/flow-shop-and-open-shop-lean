import JointWeightsTrim
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints
open scoped Classical
noncomputable section
variable {T : ℕ}


/-- The right child is entered either directly or after the left
traversal. Retain the latter's trace until the weight is projected. -/
abbrev Past (T : ℕ) := Clock T ⊕ (Clock T × Trace Word T)

def enter : Past T → Clock T
  | .inl t => t
  | .inr (_,a) => a.out

def extendWeight (D : Weight T) : Past T → Trace Word T → ℝ
  | .inl t, b => D t b
  | .inr (t,a), b => D t (Trace.append a b)

variable (c : Config) (small : c.β ≤ 1/4)
  (p q : Clock T → Law (Trace Word T)) (e : Law (Clock T))

def history : Law (Past T) :=
  Law.fork (2*c.β) (by linarith [c.lo]) (by linarith [small])
    (e.map Sum.inl) (e.map Sum.inl) (e.bind (fun t => (p t).map (fun a => Sum.inr (t,a))))

theorem historyE (g : Past T → ℝ) :
    (history c small p e).E g =
      (1-2*c.β)*e.E (fun t => g (.inl t)) +
      2*c.β*e.E (fun t => (p t).E (fun a => g (.inr (t,a)))) := by
  simp only [history,Law.forkE,Law.mapE,Law.bindE]
  ring

theorem entryLaw (f : Clock T → ℝ) :
    (history c small p e).E (fun z => f (enter z)) = (right c small e p).E f := by
  rw [historyE,right_E]
  unfold rightIn
  rw [Law.plus,Law.scale,Law.scale]
  rfl

def carryRight (D f : Weight T) :=
  e.E (fun t => (p t).E (fun a =>
    (q a.out).E (fun b => D t (Trace.append a b) * f a.out b)))

theorem projectRight (D : Weight T) (h : GoodWeight D) :
    ∃ V : Weight T, GoodWeight V ∧ ∀ f : Weight T,
      weigh (right c small e p) q V f =
        (1-2*c.β)*weigh e q D f + 2*c.β * carryRight p q e D f := by
  have hn (z : Past T) (a) : 0 ≤ extendWeight D z a := by
    rcases z with t|⟨t,b⟩
    · exact h.1 _ _
    · exact h.1 _ _
  have hu (z : Past T) (a) : extendWeight D z a ≤ 1 := by
    rcases z with t|⟨t,b⟩
    · exact h.2 _ _
    · exact h.2 _ _
  obtain ⟨V,hv,eq⟩ := project (history c small p e) enter (right c small e p)
    (entryLaw c small p e) q (extendWeight D) hn hu
  refine ⟨V,hv,fun f => ?_⟩
  rw [←eq,historyE]
  rfl

end
end FlowShop.CurrentPaths.Joint.Survival
