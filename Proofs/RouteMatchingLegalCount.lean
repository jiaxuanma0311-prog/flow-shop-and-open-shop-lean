import RouteMatchingLegalGate
namespace SharpFlow.Tests.Ports.Numbered.LocalLegal
open FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate
open MatrixWork
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 260000

variable {E X Y L S V : Type} [Nonempty V] [Fintype E]
    {φ : (V → Bool) → Bool} {G : Projection E X Y L S} {u : ℕ}

theorem onto_unit {T : Type} [Nonempty T] : ∃ f : T → Unit, Function.Surjective f := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  exact ⟨fun _ => (),fun _ => ⟨t,rfl⟩⟩

/-- Count only. The witness need not agree with the edge map used
    by the game. The old right projection itself is surjective. -/
theorem witnesses (h : Built φ G u) : ∃ f : E → X, Function.Surjective f := by
  cases h with
  | start t =>
    exact onto_unit
  | @grow E' X' Y' L' S' R J A Z Dg K _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' _ _ _ _ _ _ _ =>
    obtain ⟨i⟩ := (inferInstance : Nonempty Dg)
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    refine ⟨fun e => (e.2.2.2.2,G'.right e.2.2.2.1),?_⟩
    rintro ⟨ρ,y⟩
    obtain ⟨e,hit⟩ := G'.onto y
    exact ⟨(i,0,j,e,ρ),Prod.ext rfl hit⟩

variable {t a h z k : ℕ} [Fact (t+1).Prime] {F : Eliminate.Formula} {x v : Bits}
  (g : Compact F x v k t a h z)

theorem count_vertices (xs : Index g.M.X) :
    xs.items.length ≤ ((F.input x v k).length+2)^(1+8*h) := by
  obtain ⟨f,hf⟩ := witnesses g.chain.built
  rw [xs.size]
  have le := g.chain.le_polynomial g.ceiling (Compact.vars F x v k)
  exact (Fintype.card_le_of_surjective f hf).trans (le.trans (Nat.pow_le_pow_left (by omega) _))

theorem count_wires (w : Index g.wires.I) :
    w.items.length^2 ≤ t+1 := by
  rw [w.size]
  have d : 1 ≤ g.D := one_le_pow₀ g.chain.positive
  have h : Fintype.card g.wires.I ≤ g.D^2 := g.wires.tape
  apply (Nat.pow_le_pow_left h 2).trans
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right d (show 2*2 ≤ 16 by decide)).trans g.tiny

theorem candidates_bound {q m P : ℕ} (hp : 0 < P) (prime : P = Prime.row q+2)
    (small : m^2 ≤ P) : P^m ≤ (q+2)^36 := by
  have h : m^2 ≤ 1^2*P := by simpa using small
  have z : P^m ≤ 2^(9*P) := bounded_power (c:=1) hp h
  have out : P^m ≤ (q+2)^(4*9) := from_prime (r:=9) prime z
  exact out

theorem count_candidates (w : Index g.wires.I) (prime : t+1 = Prime.row (F.input x v k).length + 2) :
    (t+1)^w.items.length ≤ ((F.input x v k).length+2)^36 :=
  candidates_bound (Nat.succ_pos _) prime (count_wires g w)

end SharpFlow.Tests.Ports.Numbered.LocalLegal
