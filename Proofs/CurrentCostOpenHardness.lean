import CurrentCostOpenEmit
import CurrentCostOpenModel
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

/-- Reformulate ordinary P ≠ NP as a separation of language classes.
Only the Cook-Levin consequence for the natural clause input is external. -/
abbrev Class := Set (List Bool → Prop)

def Judge (m : Model) (j : Dense → Bool) :=
  m.poly (A:=Image) (B:=Bit) (fun _ x => j x)

def Separates (j : Dense → Bool) :=
  ∀ d (Q : Array2 d), FiniteBalanced Q →
    (Opt Q 6 → j (rows Q) = true) ∧ (Opt Q 8 → j (rows Q) = false)

def decision (j : Dense → Bool) (xs : List Clause) :=
  j (reduction.eval (countRows xs) (input xs))

theorem decision_poly {m : Model} {j : Dense → Bool} (fast : Judge m j) :
    m.languages (decision j) := by
  have program := m.comp (reduction.poly m) fast
  have h := m.input sourceLayout program
  simp only [feed] at h
  exact h

theorem decision_iff {j : Dense → Bool} (sep : Separates j) (xs : List Clause) :
    decision j xs = true ↔ SAT xs := by
  let u := input xs
  change j (reduction.eval (countRows xs) (u.1,u.2.1,u.2.2)) = true ↔ SAT xs
  rw [reduction_ok]
  exact (classify j sep _ _ _).trans (input_ok xs)

/-- The many-one reduction is the same program at every input length.
The record bound is for its evaluated array implementation, whose
output was identified extensionally in reduction_ok. -/
theorem gap_map (xs : List Clause) :
    let u := input xs
    ∃ (d : Nat) (Q : Array2 d), d ≤ 5781*(2*xs.length+1) ∧ FiniteBalanced Q ∧
      reduction.eval (countRows xs) u = rows Q ∧
      (transform u.1 u.2.1 u.2.2).2 ≤ 873*(4384*(2*xs.length+1))^4 ∧
      (SAT xs → Opt Q 6) ∧ (¬SAT xs → Opt Q 8) := by
  intro u
  obtain ⟨d,Q,h,b,e,w,y,no⟩ := output u.1 u.2.1 u.2.2
  refine ⟨d,Q,h.trans (Nat.mul_le_mul_left _ (row_count xs)),b,
    (reduction_ok _ _ _).trans e,?_,fun s => y ((input_ok xs).mpr s),
    fun s => no (fun sat => s ((input_ok xs).mp sat))⟩
  exact w.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (row_count xs)) 4))

variable {m : Model} {P NP : Class}
theorem distinguish (hard : CookLevin m (P = NP)) (neq : P ≠ NP) :
    ¬∃ j : Dense → Bool, Judge m j ∧ Separates j := by
  rintro ⟨j,fast,sep⟩
  exact neq (hard _ (decision_poly fast) (decision_iff sep))

/-- A rational makespan is returned as numerator and positive denominator.
The schedule itself need not be used by the decision algorithm. -/
def Approximates (ρ : ℝ) (solve : Dense → Nat × Nat) :=
  ∀ d (Q : Array2 d), FiniteBalanced Q → ∀ T : ℝ, (T = 6 ∨ T = 8) → Opt Q T →
    let u := solve (rows Q)
    0 < u.2 ∧ (∃ s, Schedule Q ((u.1 : ℝ)/u.2) s) ∧ (u.1 : ℝ)/u.2 ≤ ρ*T

def belowEight (solve : Dense → Nat × Nat) (a : Dense) :=
  decide ((solve a).1 < 8*(solve a).2)

theorem gap_of_ratio {ρ : ℝ} {solve : Dense → Nat × Nat}
    (lt : ρ < 4/3) (qual : Approximates ρ solve) : Separates (belowEight solve) := by
  intro d Q bal
  constructor
  · intro good
    obtain ⟨den,_,ratio⟩ := qual d Q bal 6 (.inl rfl) good
    have h := (div_lt_iff₀ (Nat.cast_pos.mpr den)).mp (show
      ((solve (rows Q)).1 : ℝ) / (solve (rows Q)).2 < 8 by linarith only [lt,ratio])
    apply decide_eq_true
    exact_mod_cast h
  · intro bad
    obtain ⟨den,feasible,_⟩ := qual d Q bal 8 (.inr rfl) bad
    have h := (le_div_iff₀ (Nat.cast_pos.mpr den)).mp ((bad _).mp feasible)
    apply decide_eq_false
    apply not_lt_of_ge
    exact_mod_cast h

theorem inapproximable (hard : CookLevin m (P = NP)) (neq : P ≠ NP)
    {ρ : ℝ} (lt : ρ < 4/3) :
    ¬∃ solve : Dense → Nat × Nat, m.poly (A:=Image) (B:=Pair Num Num) (fun _ x => solve x) ∧
      Approximates ρ solve := by
  rintro ⟨solve,fast,qual⟩
  have ready := m.comp fast m.compare
  exact distinguish hard neq ⟨belowEight solve,ready,gap_of_ratio lt qual⟩

#print axioms gap_map
#print axioms distinguish
#print axioms inapproximable

/-- Generic closure of string reductions under a fixed record expansion
and a subsequent polynomial-time array map. -/
structure Maps (m : Model) where
  clauses : (List Bool → List Clause) → Prop
  output : {A : Shape} → (List Bool → Σ n, A n) → Prop
  layout : ∀ p : Layout, ∀ f, clauses f → output (A:=Input) (fun x => p.read (f x))
  comp : ∀ {A B : Shape} (g : List Bool → Σ n, A n) (k : ∀ n, A n → B n),
    output (A:=A) g → m.poly (A:=A) (B:=B) k →
    output (A:=B) (fun x => ⟨(g x).1,k (g x).1 (g x).2⟩)
  dense : (List Bool → Dense) → Prop
  forget : ∀ f, output (A:=Image) f → dense (fun x => (f x).2)

def Complete3 (u : Maps m) (NP : Class) :=
  ∀ L ∈ NP, ∃ f, u.clauses f ∧ ∀ x, L x ↔ SAT (f x)

def HardGap (u : Maps m) (NP : Class) :=
  ∀ L ∈ NP, ∃ f, u.dense f ∧ ∀ x,
    ∃ (d : Nat) (Q : Array2 d), FiniteBalanced Q ∧ f x = rows Q ∧
      (L x → Opt Q 6) ∧ (¬L x → Opt Q 8)

theorem np_hard {u : Maps m} (cook : Complete3 u NP) : HardGap u NP := by
  intro L hL
  obtain ⟨f,hf,h⟩ := cook L hL
  have code := u.comp _ _ (u.layout sourceLayout f hf) (reduction.poly m)
  refine ⟨_,u.forget _ code,?_⟩
  intro x
  obtain ⟨d,Q,_,bal,e,_,yes,no⟩ := gap_map (f x)
  refine ⟨d,Q,bal,?_,fun v => yes ((h x).mp v),fun v => no (fun s => v ((h x).mpr s))⟩
  simp only [feed]
  exact e

#print axioms np_hard

/-- An explicit pass emits copies into a contiguous output table.
A read and each appended triple are one record operation. -/
def pass : List Clause → List Triple × Nat
  | [] => ([],0)
  | x::xs =>
    let t := triples x
    let rest := pass xs
    (t ++ rest.1,1+t.length+rest.2)

theorem pass_ok (xs : List Clause) :
    (pass xs).1 = xs.flatMap triples ∧ (pass xs).2 ≤ 3*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    have small : (triples x).length ≤ 2 := by cases x <;> simp [triples]
    constructor
    · rw [pass,List.flatMap_cons]
      simp only [ih.1]
    · simp only [pass,List.length_cons]
      omega

/-- Reserve one extra row for the tautology and write the list of
triples to the indexed input table. -/
def packed (ys : List Triple) : Σ n, Input n :=
  let buf := (taut::ys).toArray
  let read := fun i : Cl ys.length => buf[i.val]?.getD taut
  ⟨ys.length,fun i => (read i).1,fun i => (read i).2.1,fun i => (read i).2.2⟩

def loadInput (xs : List Clause) : (Σ n, Input n) × Nat :=
  let t := pass xs
  (packed t.1, t.2 + 1 + (taut::t.1).toArray.size)

theorem load_ok (xs : List Clause) :
    (loadInput xs).1 = ⟨countRows xs,input xs⟩ ∧ (loadInput xs).2 ≤ 5*xs.length+2 := by
  obtain ⟨a,b⟩ := pass_ok xs
  have h := row_count xs
  unfold countRows at h
  simp only [loadInput,a,List.size_toArray,List.length_cons]
  exact ⟨rfl,by omega⟩

/-- This version allows any finite schedule representation with a
polynomial-time strict deadline test. The reader need only be correct
for feasible answers on the promise. -/
theorem observable {ρ : ℝ} (lt : ρ < 4/3)
    (hard : CookLevin m (P = NP)) (neq : P ≠ NP)
    (judge : Dense → Bool) (poly : Judge m judge)
    (ok : ∀ (d : Nat) (Q : Array2 d), FiniteBalanced Q → ∀ T : ℝ,
      (T = 6 ∨ T = 8) → Opt Q T → ∃ time s, Schedule Q time s ∧ time ≤ ρ*T ∧
        (judge (rows Q) = true ↔ time < 8)) : False := by
  apply distinguish hard neq
  refine ⟨judge,poly,?_⟩
  intro d Q bal
  constructor
  · intro yes
    obtain ⟨time,_,_,bound,test⟩ := ok d Q bal 6 (.inl rfl) yes
    exact test.mpr (by linarith only [lt,bound])
  · intro no
    obtain ⟨time,s,sched,_,test⟩ := ok d Q bal 8 (.inr rfl) no
    have h : judge (rows Q) ≠ true := fun b =>
      not_lt_of_ge ((no time).mp ⟨s,sched⟩) (test.mp b)
    exact Bool.eq_false_iff.mpr h

#print axioms observable

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
