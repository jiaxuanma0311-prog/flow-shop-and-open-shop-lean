import T4.Rect
import T4.Decision
import T4.Variable

/-! Many-one hardness. The only complexity-theoretic input is ordinary
three-literal SAT completeness. There is no hardness assumption on schedules.
The external algorithms are drawn from arbitrary supplied libraries. The
uniform list comprehensions, composition, and binary comparison are explicit
program constructors. In particular, no cost field makes a function a program.
-/
namespace FinalT4

open Uniform
abbrev Bits := List Bool
abbrev Language := Bits → Prop
abbrev Languages := Set Language

/-- External deterministic polynomial-time subroutines, at their usual
input/output types. The translator outputs explicit variables and clauses. -/
structure Library where
  languages : Languages
  translate : Set (Bits → Input)
  tests : Set (Dense → Bool)
  values : Set (Dense → Nat × Nat)

/-- Ordinary 3SAT completeness, in the many-one direction.
Garey and Johnson (1979), §3.1.1, Theorem 3.1. No promise about distinct
literals, used variables, or positive clause count is needed here. -/
def ThreeSATComplete (lib : Library) (NP : Languages) : Prop :=
  ∀ L ∈ NP, ∃ r ∈ lib.translate, ∀ w, L w ↔ SAT (r w).f

/-- A bit test may use a supplied bit subroutine, or compare a supplied
binary rational value with 8. -/
inductive Test (lib : Library) : (Dense → Bool) → Prop
  | direct {j} : j ∈ lib.tests → Test lib j
  | threshold {s} : s ∈ lib.values → Test lib (belowEight s)

/-- One translation followed by a fixed bounded list program. -/
inductive MapProgram (lib : Library) : (Bits → Dense) → Prop
  | compose {r} (hr : r ∈ lib.translate) {p : Fn One Mat}
      (hp : Code (A:=One) (B:=Mat) p) :
      MapProgram lib (fun w => p (r w) ())

/-- The deterministic class with these standard compilation rules. With all
ordinary polynomial-time subroutines as the library this is P. -/
inductive Deterministic (lib : Library) : Language → Prop
  | base {L} : L ∈ lib.languages → Deterministic lib L
  | decide {f j} : MapProgram lib f → Test lib j → Deterministic lib (fun w => j (f w) = true)

def PClass (lib : Library) : Languages := { L | Deterministic lib L }

def GapImage (a : Dense) (q : Prop) : Prop :=
  ∃ (D : Type) (cat : Catalog D) (ft : Fintype D) (P : D → D → Nat),
    a = @dense D cat P ∧ @Balanced D D ft ft P ∧ (q → RealBest P 6) ∧ (¬q → RealBest P 8)

def NPHard (lib : Library) (NP : Languages) :=
  ∀ L ∈ NP, ∃ f, MapProgram lib f ∧ ∀ w, GapImage (f w) (L w)

variable {lib : Library} {NP : Languages}

theorem np_hard (hard : ThreeSATComplete lib NP) : NPHard lib NP := by
  intro L hL
  obtain ⟨r,hr,ok⟩ := hard L hL
  refine ⟨_,.compose hr uniform_compile,fun w => ?_⟩
  let f := (r w).f
  exact ⟨Index f,inferInstance,inferInstance,output f,compile_eq f,output_balanced f,
    fun h => yes_real f ((ok w).mp h),fun h => no_real f (fun u => h ((ok w).mpr u))⟩

theorem classified {a : Dense} {q : Prop} {j : Dense → Bool}
    (sep : Separates j) (ha : GapImage a q) : j a = true ↔ q := by
  obtain ⟨D,c,t,P,rfl,hp,yes,no⟩ := ha
  letI := c
  letI := t
  obtain ⟨y,n⟩ := sep P hp
  exact ⟨fun h => Classical.byContradiction (fun hn =>
    Bool.noConfusion ((n (no hn)).symm.trans h)),fun h => y (yes h)⟩

theorem collapse (hard : ThreeSATComplete lib NP) (sub : PClass lib ⊆ NP)
    {j} (fast : Test lib j) (sep : Separates j) : PClass lib = NP := by
  apply Set.Subset.antisymm sub
  intro L hL
  obtain ⟨f,hf,ok⟩ := np_hard hard L hL
  have he : L = fun w => j (f w) = true :=
    funext fun w => propext (classified sep (ok w)).symm
  rw [he]
  exact Deterministic.decide hf fast

theorem distinguish (hard : ThreeSATComplete lib NP) (sub : PClass lib ⊆ NP)
    (neq : PClass lib ≠ NP) : ¬∃ j ∈ lib.tests, Separates j := by
  rintro ⟨j,hj,sep⟩
  exact neq (collapse hard sub (.direct hj) sep)

theorem inapproximable (hard : ThreeSATComplete lib NP) (sub : PClass lib ⊆ NP)
    (neq : PClass lib ≠ NP) {ρ : ℝ} (_lo : 1 ≤ ρ) (lt : ρ < 4/3) :
    ¬∃ s ∈ lib.values, Approximates ρ s := by
  rintro ⟨s,hs,h⟩
  exact neq (collapse hard sub (.threshold hs) (gap_of_ratio lt h))

theorem theorem4_full (hard : ThreeSATComplete lib NP) (sub : PClass lib ⊆ NP) :
    NPHard lib NP ∧ (PClass lib ≠ NP → (¬∃ j ∈ lib.tests, Separates j) ∧
      ∀ ρ : ℝ, 1 ≤ ρ → ρ < 4/3 → ¬∃ s ∈ lib.values, Approximates ρ s) :=
  ⟨np_hard hard,fun h => ⟨distinguish hard sub h,fun _ lo lt => inapproximable hard sub h lo lt⟩⟩


/-- Explicit cost of composing any ordinary 3SAT translator with our
actual compiler. The source budget pays for writing both catalogs. -/
def translateAndBuild (r : Bits → Input × Nat) (w : Bits) : Dense × Nat :=
  let i := r w
  let a := compileSAT i.1.f
  (a.1,i.2 + a.2 + 4)

theorem reduction_cost (r : Bits → Input × Nat) {c d : Nat}
    (size : ∀ w, (r w).1.m + (r w).1.n + 1 ≤ (r w).2)
    (fast : ∀ w, (r w).2 ≤ c * (w.length + 1)^d) (w : Bits) :
    (translateAndBuild r w).2 ≤ (c + 10^14*c^4 + 4) * (w.length+1)^(d*4) := by
  have A := compile_cost (r w).1.f
  have B := A.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((size w).trans (fast w)) 4))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc] at B
  have hw := Nat.succ_pos w.length
  have F := (fast w).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw
    (show d ≤ d*4 by omega)))
  simp only [translateAndBuild]
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add F B) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hw))

theorem timed_map {L : Language} (r : Bits → Input × Nat)
    (hr : (fun w => (r w).1) ∈ lib.translate) (ok : ∀ w, L w ↔ SAT (r w).1.f)
    {c d : Nat} (size : ∀ w, (r w).1.m + (r w).1.n + 1 ≤ (r w).2)
    (fast : ∀ w, (r w).2 ≤ c * (w.length + 1)^d) :
    MapProgram lib (fun w => (translateAndBuild r w).1) ∧
    ∀ w, GapImage (translateAndBuild r w).1 (L w) ∧
      (translateAndBuild r w).2 ≤ (c + 10^14*c^4 + 4) * (w.length+1)^(d*4) := by
  refine ⟨.compose hr uniform_compile,fun w => ⟨?_,reduction_cost r size fast w⟩⟩
  let f := (r w).1.f
  exact ⟨Index f,inferInstance,inferInstance,output f,compile_eq f,output_balanced f,
    fun h => yes_real f ((ok w).mp h),fun h => no_real f (fun u => h ((ok w).mpr u))⟩

end FinalT4
