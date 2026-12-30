import JointExternalGraph
import JointExternalDS
namespace SharpFlow.Advice.Eliminate.Literature
open FlowShop.Game.Projection FlowShop.Walk SharpFlow.Tests.Ports
noncomputable section
theorem lower_degree (input : FHYGraph) (X : Type) [Fintype X] (u : ℕ) (hu : 16 ≤ u) :
    ∃ step : X → FlowShop.Game.Projection.Port u → X, (∀ r, Function.Injective (fun i => step i r)) ∧
      ∀ (f : X → ℝ), FlowShop.Game.avg f = 0 →
        FlowShop.Game.avg (fun i => FlowShop.Game.avg (fun r => f (step i r)) ^ 2) ≤
          1 / ((u:ℝ)^8)^2 * FlowShop.Game.avg (fun i => f i ^2) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨fun x _ => x,fun _ => Function.injective_id,fun _ _ => by simp [FlowShop.Game.avg]⟩
  | inr h =>
    have big : 1 ≤ (u^8)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    obtain ⟨A,hw,gap⟩ := regular input X (8*(u^8)^2)
      (Even.mul_right (⟨4,by norm_num⟩ : Even (8:ℕ)) _) (by omega)
    obtain ⟨p,eq⟩ := realize hw
    refine ⟨fun x r => p r x, fun r => (p r).injective,?_⟩
    intro f zero
    have up : 0 < (u:ℝ) := by positivity
    have v := gap f zero
    let g := transition (fun x r => p r x) f
    change avg (fun i => (g i)^2) ≤ 1 / ((u:ℝ)^8)^2 * avg (fun i => (f i)^2)
    rw [←square,←square]
    unfold g
    rw [eq]
    apply (sq_le_sq₀ (by unfold l2;positivity)
      (by unfold l2;positivity)).mpr v |>.trans
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    exact le_of_eq (by field_simp;ring)

theorem local_field {u d : ℕ} (hu : 16 ≤ u) (A : Type) [Fintype A]
    (size : Fintype.card A ≤ (u^8)^(d+1)) :
    ∃ q, Nat.Prime q ∧ u^8 ≤ q ∧ q < 2*u^8 ∧ Nonempty (A ↪ (Fin (d+1) → ZMod q)) := by
  have big : u ≤ u^8 := Nat.le_self_pow (by decide) _
  obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (u^8-1) (by omega)
  haveI : Fact q.Prime := ⟨prime⟩
  refine ⟨q,prime,by omega,by omega,?_⟩
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact size.trans (Nat.pow_le_pow_left (by omega) _)
end
end SharpFlow.Advice.Eliminate.Literature
