import GapGameExternal

namespace FlowShop.Game.Projection.Bundle.Compact
noncomputable section
variable {M : Bundle} {u b : ℕ} (P : M.Compact u b) (x : M.X)

/-- Interpret a record directly, with no access to the old valid-label
    predicate or its projections. -/
def holds (w : M.E → M.S) (v : P.I → Bool) : P.Slots x → Prop
  | .inl (i,j,k) => v k = (v i && v j)
  | .inr (.inl (i,j)) => v j = !v i
  | .inr (.inr (.inl (i,j))) => v j = v i
  | .inr (.inr (.inr (.inl i))) => v i = true
  | .inr (.inr (.inr (.inr (.inl i)))) => v i = false
  | .inr (.inr (.inr (.inr (.inr (e,j,i))))) => v i = P.net.bits (w e) j

theorem records_exact (w : M.E → M.S) :
    P.allowed x w ↔ ∃ v, ∀ t, P.entry x t → P.holds x w v t := by
  constructor
  · rintro ⟨v,h,out⟩
    refine ⟨v,?_⟩
    rintro (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩)
    · exact h.band _ _ _
    · exact h.bnot _ _
    · exact h.copy _ _
    · exact fun p => Or.elim p (h.one _) (fun eq => eq.symm ▸ h.ok)
    · exact h.zero _
    · intro a
      change P.net.wires e j = i at a
      subst i
      exact congrFun (out _ e.property) j
  · rintro ⟨v,r⟩
    refine ⟨v,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · exact r (.inr (.inr (.inr (.inl P.net.o)))) (Or.inr rfl)
    · exact fun i j k => r (.inl (i,j,k))
    · exact fun i j => r (.inr (.inl (i,j)))
    · exact fun i j => r (.inr (.inr (.inl (i,j))))
    · exact fun i hi => r (.inr (.inr (.inr (.inl i)))) (Or.inl hi)
    · exact fun i => r (.inr (.inr (.inr (.inr (.inl i)))))
    · exact fun e he => funext fun j =>
        r (.inr (.inr (.inr (.inr (.inr (⟨e,he⟩,j,P.net.wires e j)))))) rfl

#print axioms records_exact
end
end FlowShop.Game.Projection.Bundle.Compact
