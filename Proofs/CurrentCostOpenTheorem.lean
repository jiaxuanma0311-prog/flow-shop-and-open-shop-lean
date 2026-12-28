import CurrentCostOpenEntry
import CurrentCostOpenSource
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

/-- A single closed program on the natural list of signed clauses.
The first pass supplies the row count in unary. -/
def compiler : Algorithm := ⟨repeated,sourceArray.bind threeColumnP⟩

theorem compile_ok (xs : List Clause) :
    compiler.eval (formula xs) = codeDense (run xs).1 := by
  rw [compiler,Algorithm.eval]
  change (sourceArray.bind threeColumnP).go (repeated.go 0 (formula xs)).list.length
    (formula xs) = _
  rw [rows_header,P.go,sourceArray_at,run_eval]
  let u := input xs
  change threeColumnP.go (countRows xs) (codeInput (u.1,u.2.1,u.2.2)) =
    codeDense (reduction.eval (countRows xs) (u.1,u.2.1,u.2.2))
  rw [matrix_compiled,reduction_ok]

theorem compiled_gap (xs : List Clause) :
    ∃ (d : Nat) (Q : Array2 d), d ≤ 5781*(2*xs.length+1) ∧ FiniteBalanced Q ∧
      compiler.eval (formula xs) = codeDense (rows Q) ∧
      (run xs).2 ≤ 5*xs.length+2 + 873*(4384*(2*xs.length+1))^4 ∧
      (SAT xs → Opt Q 6) ∧ (¬SAT xs → Opt Q 8) := by
  obtain ⟨d,Q,b,bal,e,time,yes,no⟩ := run_ok xs
  rw [compile_ok,e]
  exact ⟨d,Q,b,bal,rfl,time,yes,no⟩

/-- Binary inputs, finite tuples, arrays and naturals have their usual
explicit encodings. No scheduling or clause operation is a primitive
of this machine-model interface. -/
def bits := codeList W.bit
structure Standard (D : Class) where
  poly : (W → W) → Prop
  simulate : ∀ p : Algorithm, poly p.eval
  compose : ∀ {f g}, poly f → poly g → poly (fun w => g (f w))
  accepts : ∀ {L : List Bool → Prop} {f}, poly f →
    (∀ x, (f (bits x)).ok = true ↔ L x) → L ∈ D

variable {D NP : Class} {m : Standard D}

/-- The only source-problem premise is the NP-hardness of 3-CNF-SAT
on lists of clauses of at most three signed literals. -/
def ThreeSAT (m : Standard D) (NP : Class) :=
  ∀ L ∈ NP, ∃ f, m.poly f ∧ ∀ x,
    ∃ xs, f (bits x) = formula xs ∧ (L x ↔ SAT xs)

def Gap (m : Standard D) (NP : Class) :=
  ∀ L ∈ NP, ∃ f, m.poly f ∧ ∀ x, ∃ (d : Nat) (Q : Array2 d),
    FiniteBalanced Q ∧ f (bits x) = codeDense (rows Q) ∧
      (L x → Opt Q 6) ∧ (¬L x → Opt Q 8)

theorem np_hard (source : ThreeSAT m NP) : Gap m NP := by
  intro L hl
  obtain ⟨f,fast,conv⟩ := source L hl
  refine ⟨_,m.compose fast (m.simulate compiler),?_⟩
  intro x
  obtain ⟨xs,h,iff⟩ := conv x
  obtain ⟨d,Q,_,bal,e,_,yes,no⟩ := compiled_gap xs
  rw [h]
  exact ⟨d,Q,bal,e,fun y => yes (iff.mp y),fun z => no (fun w => z (iff.mpr w))⟩

def SolvesGap (j : W → W) :=
  ∀ (d : Nat) (Q : Array2 d), FiniteBalanced Q →
    (Opt Q 6 → (j (codeDense (rows Q))).ok = true) ∧
    (Opt Q 8 → (j (codeDense (rows Q))).ok = false)

theorem distinguish (source : ThreeSAT m NP) (incl : D ⊆ NP) (sep : D ≠ NP) :
    ¬∃ j, m.poly j ∧ SolvesGap j := by
  rintro ⟨j,fast,correct⟩
  apply sep
  apply Set.Subset.antisymm incl
  intro L hl
  obtain ⟨f,p,hf⟩ := np_hard source L hl
  apply m.accepts (m.compose p fast)
  intro x
  obtain ⟨d,Q,bal,e,yes,no⟩ := hf x
  rw [e]
  obtain ⟨a,b⟩ := correct _ Q bal
  constructor
  · intro accept
    by_contra bad
    rw [b (no bad)] at accept
    contradiction
  · intro y
    exact a (yes y)

def approx (ρ : ℝ) (s : W → W) :=
  ∀ (d : Nat) (Q : Array2 d), FiniteBalanced Q → ∀ T : ℝ, (T = 6 ∨ T = 8) → Opt Q T →
    ∃ u v : Nat, s (codeDense (rows Q)) = .pair (.nat u) (.nat v) ∧ 0 < v ∧
      (∃ z, Schedule Q ((u : ℝ)/v) z) ∧ (u : ℝ)/v ≤ ρ*T

def deadline : Algorithm := ⟨.nil,P.arg.l.lt ((P.lit 8).mul P.arg.r)⟩

theorem deadline_ok (u v : Nat) :
    (deadline.eval (.pair (.nat u) (.nat v))).ok = decide (u < 8*v) := rfl

theorem test_ratio {ρ : ℝ} (lt : ρ < 4/3) {s : W → W} (r : approx ρ s) :
    SolvesGap (fun w => deadline.eval (s w)) := by
  intro d Q b
  constructor
  · intro y
    obtain ⟨u,v,read,den,_,bound⟩ := r d Q b 6 (.inl rfl) y
    change (deadline.eval (s (codeDense (rows Q)))).ok = true
    rw [read,deadline_ok]
    have h := (div_lt_iff₀ (Nat.cast_pos.mpr den)).mp (show (u : ℝ) / v < 8 by
      linarith only [lt,bound])
    apply decide_eq_true
    exact_mod_cast h
  · intro z
    obtain ⟨u,v,read,den,feasible,_⟩ := r d Q b 8 (.inr rfl) z
    change (deadline.eval (s (codeDense (rows Q)))).ok = false
    rw [read,deadline_ok]
    have h := (le_div_iff₀ (Nat.cast_pos.mpr den)).mp ((z _).mp feasible)
    apply decide_eq_false
    apply not_lt_of_ge
    exact_mod_cast h

theorem inapproximable (source : ThreeSAT m NP) (incl : D ⊆ NP) (sep : D ≠ NP)
    {ρ : ℝ} (lt : ρ < 4/3) :
    ¬∃ s, m.poly s ∧ approx ρ s := by
  rintro ⟨s,fast,r⟩
  exact distinguish source incl sep
    ⟨_,m.compose fast (m.simulate deadline),test_ratio lt r⟩

/-- For other finite descriptions of schedules, only the strict deadline
comparison has to be observable in polynomial time on feasible answers. -/
theorem observable (source : ThreeSAT m NP) (incl : D ⊆ NP) (sep : D ≠ NP)
    {ρ : ℝ} (lt : ρ < 4/3) {solve read : W → W}
    (fast : m.poly solve) (access : m.poly read)
    (ok : ∀ (d : Nat) (Q : Array2 d), FiniteBalanced Q → ∀ T : ℝ,
      (T = 6 ∨ T = 8) → Opt Q T → ∃ time z, Schedule Q time z ∧ time ≤ ρ*T ∧
        ((read (solve (codeDense (rows Q)))).ok = true ↔ time < 8)) : False := by
  apply distinguish source incl sep
  refine ⟨_,m.compose fast access,?_⟩
  intro d Q bal
  constructor
  · intro yes
    obtain ⟨time,_,_,bound,test⟩ := ok d Q bal 6 (.inl rfl) yes
    exact test.mpr (by linarith only [lt,bound])
  · intro no
    obtain ⟨time,z,sched,_,test⟩ := ok d Q bal 8 (.inr rfl) no
    apply Bool.eq_false_iff.mpr
    exact fun h => not_lt_of_ge ((no time).mp ⟨z,sched⟩) (test.mp h)

#print axioms observable
#print axioms compiled_gap
#print axioms np_hard
#print axioms distinguish
#print axioms inapproximable

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
