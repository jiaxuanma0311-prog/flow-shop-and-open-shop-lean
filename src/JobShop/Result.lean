import JobShop.Thm03
import JobShop.Public
import JobShop.Serial

/-! Public statements. The table exposes only job and circuit counts and
    processing times in cyclic order. No labels or PCP data are given to a solver. -/
namespace JS
open BoolSys Public
noncomputable section
variable {m : ℕ} {γ ε : ℝ}

/-- This statement concerns the mathematical gap on the explicit table.
    Both variants use the same constants and the same threshold calculation. -/
theorem public_gap (hm : 2 ≤ m) (hp : 0 < ε) (hγ : 0 < γ) (Δ : ℕ) :
    ∃ (a : ℚ) (d : ℕ), suitable m a ε ∧ 0 < d ∧
      ((m:ℝ)-ε)*(1+2*(a:ℝ)) < (1-3*(a:ℝ))*m ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (φ : E → Clause V),
        OccBound φ Δ → (∀ v, ∃ e i, (φ e).name i = v) →
        limit m d Δ a ≤ Fintype.card E → ∀ rot : Bool,
        let I := construct φ m d Δ a rot
        let X := flatten I
        let W := I.scale
        0 < W ∧ X.valid rot ∧ (X.unary : ℝ) ≤ (m+(a:ℝ))*W ∧
        ((∃ z, ∀ e, (φ e).holds z) →
          ∃ C : ℕ, (∃ S, X.Schedule S C) ∧ (C:ℝ) ≤ (1+2*(a:ℝ))*W) ∧
        (Gap φ γ → ∀ C, X.feasible C → (1-3*(a:ℝ))*m*W ≤ C) := by
  have mp : 0 < m := by omega
  obtain ⟨a,hs⟩ := choose_eta mp hp
  have h1 : (a:ℝ) ≤ 1 := by linarith [hs.2.1]
  obtain ⟨d,hd,hl⟩ := length_exists Δ mp hs.1 h1 hγ
  refine ⟨a,d,hs,hd,strict_gap hs,?_⟩
  intro V E _ _ φ ho cv hM rot
  let I := construct φ m d Δ a rot
  obtain ⟨hw,hv,hu,yes,no⟩ := (reduction rot mp hs.1 h1 hd hl ho cv hM).2.1
  refine ⟨hw,flatten_valid I hv,?_,?_,?_⟩
  · rw [unary_eq];exact hu
  · intro sat
    obtain ⟨S,C,u,b⟩ := yes sat
    exact ⟨C,⟨_,out_schedule I u⟩,b⟩
  · intro neg C hf
    obtain ⟨hc,S,z⟩ := (feasible_iff I C).mp hf
    exact no neg S C hc z

theorem public_threshold (P : PCP) (Det : Deterministic) (sh : SizeSH Det)
    (hm : 2 ≤ m) (hp : 0 < ε) (he : ε < (m:ℝ)-1)
    (rot : Bool) (alg : Flat m → ℝ)
    (exec : Evaluation P Det m rot (lift (withEmpty alg))) :
    ¬ PositiveApprox m rot ε alg := by
  intro app
  exact thm03_conditional P Det sh hm hp he rot _ exec
    (to_internal (extend_positive app (by linarith)))

end
end JS
