import RouteMatchingProvider
namespace SharpFlow.Tests.Ports.Numbered
open Finset FlowShop.Walk Search
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000

open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint.Forest FlowShop.CurrentPaths.Seed

variable {X : Type} {n d u P : ℕ} (H : Provider) (e : X ≃ Fin n)
def degreeOf (u : ℕ) := 8*(u^8)^2

theorem degreeOk (hu : 16 ≤ u) : Even (degreeOf u) ∧ 6 ≤ degreeOf u := by
  have positive : 1 ≤ (u^8)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact ⟨Even.mul_right (⟨4,by norm_num⟩ : Even (8:ℕ)) _,by unfold degreeOf;omega⟩

theorem fixedOk : Even ((2:ℕ)^13) ∧ 6 ≤ (2:ℕ)^13 :=
  ⟨⟨2^12,by norm_num⟩,by norm_num⟩

variable [Fintype X]

theorem avg_reindex (f : X → ℝ) :
    avg (fun i => f (e.symm i)) = avg f := by
  rw [avg,avg,Equiv.sum_comp e.symm f,Fintype.card_congr e.symm]

theorem norm_reindex (f : X → ℝ) :
    l2 (fun i => f (e.symm i)) = l2 f :=
  congrArg Real.sqrt (avg_reindex e (fun i => (f i)^2))

theorem transport (even : Even d) (big : 6 ≤ d) :
    Spectral (walk H e d) := by
  intro f zero
  have ok := raw_input H even big n
  have h := ok.2
    (fun i => f (e.symm i)) ((avg_reindex e f).trans zero)
  rw [←rotation_eq H even n] at h
  have eq :
      (fun i => transition (walk H e d) f (e.symm i)) =
      transition (rotation H n d)
        (fun i => f (e.symm i)) := by
    funext x
    simp only [transition,walk,move,read_eq,e.apply_symm_apply]
  rw [←eq,norm_reindex,norm_reindex] at h
  simpa only [Fintype.card_fin] using h

theorem fixed : Spectral (walk H e (2^13)) := transport H e fixedOk.1 fixedOk.2

/- Use wherever the old interface demanded a walk for alternative
    Fintype instances. No choice of graph or ports remains. -/
omit [Fintype X] in
theorem chosen (f : Fintype X) (g : Fintype (Fin (2^13))) :
    @Spectral X (Fin (2^13)) f g (walk H e (2^13)) :=
  by
    rw [Subsingleton.elim g (Fin.fintype (2^13))]
    exact @fixed X n H e f

theorem reduced (hu : 16 ≤ u) :
    let p := walk H e (degreeOf u)
    (∀ k, Function.Injective (fun i => p i k)) ∧
    ∀ (f : X → ℝ), FlowShop.Game.avg f = 0 →
      FlowShop.Game.avg (fun i => FlowShop.Game.avg (fun r => f (p i r)) ^ 2) ≤
        1 / ((u:ℝ)^8)^2 * FlowShop.Game.avg (fun i => f i ^2) := by
  intro p
  refine ⟨fun k => (bij H e k).injective,?_⟩
  intro f zero
  cases isEmpty_or_nonempty X with
  | inl empty => simp [FlowShop.Game.avg]
  | inr ne =>
    have up : 0 < (u:ℝ) := by positivity
    have v := transport H e (degreeOk hu).1 (degreeOk hu).2 f zero
    change avg (fun i => (transition p f i)^2) ≤ 1 / ((u:ℝ)^8)^2 * avg (fun i => f i ^2)
    rw [←square,←square]
    rw [Fintype.card_fin] at v
    apply (sq_le_sq₀ (by unfold l2;positivity)
      (by unfold l2;positivity)).mpr v |>.trans
    unfold degreeOf
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    exact le_of_eq (by field_simp;ring)

theorem seed [Nonempty X] (hp : 2 ≤ P) :
    let p := follow (walk H e (2^13)) (turns P)
    (∀ k, Function.Bijective (fun i => p i k)) ∧ mixes p (1/(P:ℝ)^300) := by
  intro p
  have a := fixed H e
  have perm := fun i : Fin (2^13) => bij H e i
  have m := mix13 _ (Fintype.card_fin _) a
  exact ⟨permutes _ perm _,fun f => (mix_from_spectral _ m perm _ f).trans (walk_error hp)⟩

include H e in
theorem seed_ports [Nonempty X] (hp : 2 ≤ P) :
    FlowShop.CurrentPaths.Joint.Forest.Ports X (PortString P) P :=
  ⟨follow (walk H e (2^13)) (turns P),seed H e hp⟩

end SharpFlow.Tests.Ports.Numbered
