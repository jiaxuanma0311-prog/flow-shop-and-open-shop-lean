import T2.GameCircuit
import T2.GameFirst
import T2.GameFrame

namespace FinalT2.GameFinal
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate UniformWork Literature
open GamePoly Build GameProgram
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 9500

variable {D : Class} {m : Native D} {H : SharpFlow.Tests.Ports.Numbered.Provider}
  {p : Parameters} {E : Work.Provider p} {Q : Tables E} {a z c : ℕ}

def Written (s : W) {xs : List Clause} (r : Output H E a z c xs) : Prop :=
  s.fst = Loop.frame r.source ∧
  (letI := r.source.eqE
   ∀ e, GamePoly.read s.fst.snd.snd.snd.fst (GamePoly.idx r.source.state.order.E e) = edge r.source e) ∧
  (letI := r.source.eqX
   ∀ x, let parser := Function.invFun (GameCircuit.name r.source x)
        (GamePoly.read s.snd (GamePoly.idx r.source.state.order.X x)).list.foldr
          (Polish.run parser) [] = [GameTuple.circuit r.source r.chain.sizes x])

theorem lemma2 (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass))
    (ports : PortPoly.Routine m H) (dec : GamePoly.Decode.Canonical m Q)
    (ds : DS14) :
    ∃ a z c, 1 ≤ z ∧ 16*(30*a+1) < z ∧
    ∃ f R, m.poly f ∧ ∀ xs, ∃ r : Output H E a z c xs,
      Written (f (formula xs)) r ∧ r.bills.sum ≤ Polynomial.eval (N c xs) R ∧ Checked xs r := by
  obtain ⟨a,z,c,hz,hb,f,R,fast,good⟩ := GameProgram.lemma2 ops measure ports dec ds
  refine ⟨a,z,c,hz,hb,_,R,m.pair fast
    (m.compose (m.right fast) (GameCircuit.batch_poly m)),?_⟩
  intro xs
  obtain ⟨r,eq,time,proof⟩ := good xs
  refine ⟨r,?_,time,proof⟩
  rw [eq]
  exact ⟨rfl,fun e => GamePoly.read_edge r.source e,
    fun x => GameCircuit.writes r.source x r.chain.sizes⟩


theorem root_pow {P z : ℕ} (hz : 0 < z) : ((P:ℝ) ^ (1/(z:ℝ)))^z = (P:ℝ) := by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),one_div,
    inv_mul_cancel₀ (by positivity),Real.rpow_one]

theorem scale {xs : List Clause} {r : Output H E a z c xs}
    (hz : 1 ≤ z) (checked : Checked xs r) :
    r.w = ⌈((t c xs + 1 : ℕ) : ℝ) ^ (1/(z:ℝ))⌉₊ := by
  let X := ((t c xs + 1 : ℕ) : ℝ) ^ (1/(z:ℝ))
  have hx : X^z = ((t c xs + 1 : ℕ) : ℝ) := root_pow hz
  have pos : 0 ≤ X := by unfold X; positivity
  apply le_antisymm
  · apply checked.ceiling
    have h := pow_le_pow_left₀ pos (Nat.le_ceil X) z
    rw [hx] at h
    exact_mod_cast h
  · apply Nat.ceil_le.mpr
    by_contra! lt
    have h := pow_lt_pow_left₀ lt (by positivity) (show z ≠ 0 by omega)
    rw [hx] at h
    exact (Nat.not_lt_of_ge checked.scale) (by exact_mod_cast h)

theorem sixteenth {P i : ℕ} (h : i^16 ≤ P) :
    (i:ℝ) ≤ (P:ℝ)^(1/(16:ℝ)) := by
  by_contra! lt
  have t := pow_lt_pow_left₀ lt (by positivity) (show (16:ℕ) ≠ 0 by decide)
  have r : ((P:ℝ)^(1/(16:ℝ)))^16 = (P:ℝ) := by
    simpa only [Nat.cast_ofNat] using root_pow (P:=P) (z:=16) (by decide)
  rw [r] at t
  exact (Nat.not_lt_of_ge h) (by exact_mod_cast t)

#print axioms scale
#print axioms sixteenth
#print axioms lemma2
end FinalT2.GameFinal

namespace FinalT2.GamePaper.Squared
open FlowShop.Game.Projection.Bundle.Apply
open FlowShop.Game.Projection.Bundle.Apply.Work.Build
variable {V : Type} [Fintype V] {φ : (V → Bool) → Bool}
    {a top T : ℕ} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {ext : Work.Provider p} (Q : Tables ext) (ok : p.Fits a)

noncomputable def iterate (large : minimum p a ≤ T) :
    (n : ℕ) → Frame φ top a (overhead a p.A) ((T^(8^n))^2) →
    Frame φ top a (overhead a p.A) (T^2)
  | 0, g => by simpa only [pow_zero,pow_one] using g
  | n+1, g => iterate large n (descend H Q ok
      (large.trans (Nat.le_self_pow (by positivity) _))
      (by rw [pow_succ 8 n,pow_mul,pow_right_comm _ 8 2] at g;exact g))

#print axioms iterate
end FinalT2.GamePaper.Squared

namespace FinalT2.GameFinal
open FlowShop.Game.Projection Bundle.Apply Bundle.Apply.Work Bundle.Apply.Work.Build
variable {p : Parameters} {E : Work.Provider p}

/-- The mask is a representation of five fixed gate relations.
    It cannot encode any additional choice of how to reduce a game. -/
theorem tables_unique (Q R : Tables E) : Q = R := by
  have mask {I : Type} (N : Net I) : Subsingleton (Mask N) := by
    constructor
    rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩
    congr 1 <;> apply Subsingleton.elim
  cases Q with
  | mk q =>
    cases R with
    | mk r =>
      congr 1
      funext n t start low half ht hn bits S f s small short enough
      have same {n t A C k : ℕ} {S : Type} [Fintype S] [Nonempty S]
          (D : Work.Decoder n t A C k S) : Subsingleton (Physical D) := by
        constructor
        rintro ⟨l⟩ ⟨u⟩
        congr 1
        funext X fx nx pred dom ord b i r
        exact (mask _).elim _ _
      exact (same _).elim _ _

#print axioms tables_unique
end FinalT2.GameFinal



