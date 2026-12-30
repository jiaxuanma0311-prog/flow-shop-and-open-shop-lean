import RouteMatchingTree
namespace SharpFlow.Tests.Ports.Search
open Finset FlowShop.Walk
set_option maxHeartbeats 800000
variable {X : Type} [DecidableEq X]


/-- The inner recursion processes the rows from right to left in the
    supplied enumeration. Matching is the composition of the swaps
    accumulated so far. No choice of a perfect matching enters the code. -/
def cover (A : Matrix X) (xs : List X) (u : ℕ) : List X → Path X × ℕ
  | [] => ([],0)
  | r::l =>
    let p := cover A xs u l
    let z := extend A xs u p.1 r xs.length [(r,[])]
    (z.1++p.1,p.2 + (z.2 + 8*(z.1.length+1)))

def phaseBudget (n u : ℕ) := n * stepBudget n u + 8*(n+1)

variable [Fintype X] {A : Matrix X} {xs : List X} {d : ℕ}

theorem cover_ok (h : Regular A (d+1)) (all : ∀ i, i ∈ xs) (u : ℕ)
    (l : List X) (len : l.length ≤ xs.length) :
    let out := cover A xs u l
    out.1.length ≤ l.length * xs.length ∧
    out.2 ≤ l.length * phaseBudget xs.length u ∧
    ∀ i ∈ l, 0 < A i (act out.1 i) := by
  induction l with
  | nil => simp [cover]
  | cons r l ih =>
    rw [List.length_cons] at len
    have lt : l.length ≤ xs.length := by omega
    obtain ⟨ps,pt,holds⟩ := ih lt
    have small := ps.trans (Nat.mul_le_mul_right xs.length lt)
    obtain ⟨zs,zt,ok⟩ := augment h all u small xs.length (initial A _ r) (by simp)
    simp only [cover,List.length_append,List.length_cons,Nat.succ_mul l.length]
    refine ⟨(Nat.add_le_add zs ps).trans (le_of_eq (Nat.add_comm _ _)),?_,?_⟩
    · apply Nat.add_le_add pt
      exact Nat.add_le_add zt (Nat.mul_le_mul_left _ (Nat.succ_le_succ zs))
    intro i hi
    rw [act_append]
    exact ok i ((List.mem_cons.mp hi).imp_right (holds i))

/-- Delete the computed permutation from every adjacency query. -/
def residual (A : Matrix X) (p : Path X) (i j : X) :=
  A i j - if act p i = j then 1 else 0

omit [Fintype X] in
theorem restore {p : Path X} (positive : ∀ i, 0 < A i (act p i)) (i j : X) :
    A i j = residual A p i j + if act p i = j then 1 else 0 := by
  unfold residual
  symm
  apply Nat.sub_add_cancel
  split
  · subst j; exact positive _
  exact Nat.zero_le _

theorem remove (h : Regular A (d+1)) {p : Path X} (positive : ∀ i, 0 < A i (act p i)) :
    Regular (residual A p) d := by
  constructor
  · intro i
    have z := h.rows i
    simp_rw [restore positive i,sum_add_distrib] at z
    simpa using z
  · intro j
    have z := h.cols j
    have r (i) : act p i = j ↔ i = (asPerm p).symm j := by
      rw [←perm_act]
      exact Equiv.apply_eq_iff_eq_symm_apply _
    simp_rw [fun i => restore positive i j,sum_add_distrib,r] at z
    simpa using z

/-- Entry evaluation in a residual matrix adds one path traversal, one
    comparison and one subtraction. The last pass writes both directions
    of the port permutation for each row. -/
def lookupCost (l : ℕ) := 6*l + 6
def emitCost (n l : ℕ) := (n+1)*(lookupCost l+12)

def build (xs : List X) : (d : ℕ) → Matrix X → ℕ → (Fin d → Path X) × ℕ
  | 0, _, _ => (Fin.elim0,0)
  | t+1, A, u =>
    let p := cover A xs u xs
    let z := build xs t (residual A p.1) (u + lookupCost p.1.length)
    (Fin.cons p.1 z.1,p.2 + emitCost xs.length p.1.length + z.2)

def passBudget (n u : ℕ) :=
  n*phaseBudget n u + emitCost n (n*n)

theorem pass_mono (n : ℕ) {u v : ℕ} (le : u ≤ v) :
    passBudget n u ≤ passBudget n v := by
  unfold passBudget phaseBudget stepBudget stepCost
  gcongr

theorem build_ok (h : Regular A d) (all : ∀ i, i ∈ xs) (u : ℕ) :
    let n := xs.length
    let out := build xs d A u
    (∀ i j, A i j = ∑ k, if act (out.1 k) i = j then 1 else 0) ∧
    (∀ k, (out.1 k).length ≤ n*n) ∧
    out.2 ≤ d * passBudget n (u + d * lookupCost (n*n)) := by
  induction d generalizing A u with
  | zero =>
    refine ⟨?_,fun k => Fin.elim0 k,by simp [build]⟩
    intro i j
    have le := single_le_sum (s:=univ) (f:=A i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [h.rows] at le
    simp [Nat.eq_zero_of_le_zero le]
  | succ d ih =>
    let n := xs.length
    let p := cover A xs u xs
    have good := cover_ok h all u xs le_rfl
    have short : p.1.length ≤ n*n := good.1
    have positive : ∀ i, 0 < A i (act p.1 i) := fun i => good.2.2 i (all i)
    let v := u + lookupCost p.1.length
    let z := build xs d (residual A p.1) v
    obtain ⟨matrix,size,cost⟩ := ih (remove h positive) v
    change (∀ i j, A i j = ∑ k, if act ((Fin.cons p.1 z.1 : Fin (d+1) → Path X) k) i = j then 1 else 0) ∧
        (∀ k, ((Fin.cons p.1 z.1 : Fin (d+1) → Path X) k).length ≤ n*n) ∧
        p.2 + emitCost n p.1.length + z.2 ≤ (d+1)*passBudget n (u+(d+1)*lookupCost (n*n))
    refine ⟨?_,?_,?_⟩
    · intro i j
      rw [restore positive,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [Nat.add_comm]
      exact congrArg (_ + ·) (matrix i j)
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using short
      intro j
      rw [Fin.cons_succ]
      exact size j
    · let b := u+(d+1)*lookupCost (n*n)
      have le : lookupCost p.1.length ≤ lookupCost (n*n) := by unfold lookupCost;omega
      have front : p.2 + emitCost n p.1.length ≤ passBudget n b := by
        apply le_trans _ (pass_mono n (Nat.le_add_right u ((d+1)*lookupCost (n*n))))
        apply Nat.add_le_add good.2.1
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)
      have pay : v + d*lookupCost (n*n) ≤ b := by
        unfold v b
        rw [Nat.succ_mul]
        omega
      rw [Nat.succ_mul d,Nat.add_comm (d*_)]
      exact Nat.add_le_add front (cost.trans (Nat.mul_le_mul_left _ (pass_mono n pay)))

end SharpFlow.Tests.Ports.Search

