import RouteMatchingBuild
namespace SharpFlow.Tests.Ports.Search
open Finset FlowShop.Walk
set_option maxHeartbeats 800000
variable {X : Type} [DecidableEq X]


/-- Arithmetic and comparison cost, with indexed matrix access and
    constant-time list constructors. The summand outside passBudget
    accounts for the input and output enumerations and the d-deep
    Fin.cons lookups when converting the path family to a rectangular
    table. The n path evaluations per port were charged in emitCost. -/
def overhead (n d : ℕ) := 8*(n+1)+8*(d+1)^2
def limit (n d : ℕ) := 120*(d+1)^2*(n+1)^6

theorem polynomial (n d : ℕ) :
    d * passBudget n (1 + d * lookupCost (n*n)) + overhead n d ≤ limit n d := by
  have b : passBudget n (1+d*lookupCost (n*n)) ≤ 100*(d+1)*(n+1)^6 := by
    unfold passBudget phaseBudget stepBudget stepCost emitCost lookupCost
    linarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),
      Nat.zero_le (n^4),Nat.zero_le (n^5),Nat.zero_le (n^6),Nat.zero_le d,
      Nat.zero_le (d*n),Nat.zero_le (d*n^2),Nat.zero_le (d*n^3),
      Nat.zero_le (d*n^4),Nat.zero_le (d*n^5),Nat.zero_le (d*n^6)]
  have c : d * passBudget n (1+d*lookupCost (n*n)) ≤ 100*(d+1)^2*(n+1)^6 := by
    apply (Nat.mul_le_mul (show d ≤ d+1 by omega) b).trans
    exact le_of_eq (by ring)
  have e : n+1 ≤ (d+1)^2*(n+1)^6 :=
    (Nat.le_self_pow (show 6 ≠ 0 by decide) (n+1)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have f : (d+1)^2 ≤ (d+1)^2*(n+1)^6 := Nat.le_mul_of_pos_right _ (by positivity)
  unfold overhead limit
  linarith only [c,e,f,Nat.zero_le ((d+1)^2*(n+1)^6)]

def ports (xs : List X) (d : ℕ) (A : Matrix X) (k : Fin d) :=
  asPerm ((build xs d A 1).1 k)

def step (xs : List X) (d : ℕ) (A : Matrix X) (x : X) (k : Fin d) :=
  act ((build xs d A 1).1 k) x

/-- The stored rows are indexed by port and the columns follow the
    supplied vertex order. All choices are first hits in explicit lists. -/
def table (xs : List X) (d : ℕ) (A : Matrix X) : List (List X) × ℕ :=
  let out := build xs d A 1
  ((List.finRange d).map (fun k =>
    let p := out.1 k
    xs.map (act p)), out.2 + overhead xs.length d)

theorem table_rows (xs : List X) (d : ℕ) (A : Matrix X) :
    (table xs d A).1 = (List.finRange d).map (fun k => xs.map (fun i => step xs d A i k)) :=
  rfl

theorem step_eq (xs : List X) (d : ℕ) (A : Matrix X) (x : X) (k : Fin d) :
    step xs d A x k = ports xs d A k x := (perm_act _ _).symm

theorem bijective (xs : List X) (d : ℕ) (A : Matrix X) (k : Fin d) :
    Function.Bijective (fun x => step xs d A x k) := by
  simp_rw [step_eq]
  exact (ports xs d A k).bijective

variable [Fintype X] {d : ℕ} {A : Matrix X} {xs : List X}

/-- The numerical algorithm satisfies the original realize interface
    for every regular matrix, including d=0 and the empty matrix. -/
theorem computed (h : Regular A d) (all : ∀ i, i ∈ xs) :
    (table xs d A).2 ≤ limit xs.length d ∧
    (∀ x y, A x y = ∑ k, if step xs d A x k = y then 1 else 0) ∧
    transition (step xs d A) = applyMatrix A d := by
  obtain ⟨eq,_,cost⟩ := build_ok h all 1
  refine ⟨(Nat.add_le_add_right cost _).trans (polynomial _ _),eq,?_⟩
  funext g x
  rw [transition,avg,Fintype.card_fin,applyMatrix]
  simp_rw [eq x,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  simp [step]

theorem realize_checked (h : Regular A d) (all : ∀ i, i ∈ xs) :
    transition (fun x k => ports xs d A k x) = applyMatrix A d := by
  simp_rw [←step_eq]
  exact (computed h all).2.2

theorem spectral (h : Regular A d) (all : ∀ i, i ∈ xs)
    (norm : ∀ g, avg g = 0 → l2 (applyMatrix A d g) ≤ 2*Real.sqrt (2/(d:ℝ))*l2 g) :
    Spectral (step xs d A) := by
  intro g zero
  rw [Fintype.card_fin,(computed h all).2.2]
  exact norm g zero

theorem walk [Nonempty X] (h : Regular A (2^13)) (all : ∀ i, i ∈ xs)
    (norm : ∀ g, avg g = 0 →
      l2 (applyMatrix A (2^13) g) ≤ 2*Real.sqrt (2/((2^13:ℕ):ℝ))*l2 g) :
    Mixing (transition (step xs (2^13) A)) (1/32) :=
  mix13 _ (Fintype.card_fin _) (spectral h all norm)

/-- The Fin n version has no enumeration input. -/
theorem indexed {n : ℕ} {B : Matrix (Fin n)} (h : Regular B d) :
    (table (List.finRange n) d B).2 ≤ 120*(d+1)^2*(n+1)^6 ∧
    (∀ k, Function.Bijective (fun x => step (List.finRange n) d B x k)) ∧
    transition (step (List.finRange n) d B) = applyMatrix B d := by
  obtain ⟨fee,_,eq⟩ := computed h (fun i => List.mem_finRange i)
  rw [List.length_finRange] at fee
  exact ⟨fee,bijective _ _ _,eq⟩

end SharpFlow.Tests.Ports.Search

#print axioms SharpFlow.Tests.Ports.Search.computed
#print axioms SharpFlow.Tests.Ports.Search.indexed

