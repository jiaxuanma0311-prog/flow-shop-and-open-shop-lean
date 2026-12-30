import JobShop.Result
import JobShop.PublicOpt

/-! An optimizer supplied only with the explicit table suffices.
    The mathematical transfer separates the decision-and-count proof from
    the machine interface used in the final conditional statement. -/
namespace JS
open Public
noncomputable section

theorem transfer (P : PCP) {m : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hp : 0 < ε)
    (he : ε < (m:ℝ)-1) (rot : Bool) (alg : Flat m → ℝ)
    (approx : OptApprox m rot ε alg) :
    ∃ (a : ℚ) (d : ℕ), suitable m a ε ∧ 0 < d ∧
      lengthOK P.Δ d m a P.γ ∧
      (∀ x, (plan P m d rot a x).run a (lift (withEmpty alg)) = true ↔ x.Sat) ∧
      ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ x : CNF, 4 ≤ x.N →
        (workload P m d rot a x : ℝ)^r ≤ (2:ℝ)^(c*(x.N:ℝ)^(1-1/(24*(d:ℝ)))) := by
  have mp : 0 < m := by omega
  obtain ⟨a,hs⟩ := choose_eta mp hp
  have h1 : (a:ℝ) ≤ 1 := by linarith [hs.2.1]
  obtain ⟨d,hd,hl⟩ := length_exists P.Δ mp hs.1 h1 P.pos
  refine ⟨a,d,hs,hd,hl,?_,?_⟩
  · exact fun x => (prepare P rot mp hd hs.1 h1 hl x).correct
      (lift_opt approx (by linarith)) he hs
  · exact fun r => ⟨_,coefficient_pos P m hd a ((overhead P m d a+6)*r),
      fun x hx => time_bound x rot hx mp hd hs.1 h1 hl r⟩

theorem theorem3 (P : PCP) (Det : Deterministic) (sh : SizeSH Det)
    {m : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hp : 0 < ε) (he : ε < (m:ℝ)-1)
    (rot : Bool) (alg : Flat m → ℝ)
    (exec : Evaluation P Det m rot (lift (withEmpty alg))) :
    ¬ OptApprox m rot ε alg := by
  intro h
  exact public_threshold P Det sh hm hp he rot alg exec ((ratio_iff (by linarith)).mp h)

end
end JS
