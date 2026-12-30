import JobShop.GreedyCore
import JobShop.Code
import JobShop.SizeCore

namespace JS.Greedy
open Finset JS.Code
open scoped Classical
noncomputable section

section Colors
variable {O : Type} [Fintype O] (N : O → Finset O) {n : ℕ}

def colorTest (n : ℕ) : Test O (Fin (n+1)) :=
  fun x y a b => decide (y ∈ N x → a ≠ b)

def coloring (n : ℕ) := run (colorTest N n) 0

theorem coloring_ok (symm : ∀ x y, y ∈ N x → x ∈ N y) (deg : ∀ x, (N x).card ≤ n) :
    let c := (coloring N n).table
    ∀ x y, y ∈ N x → c x = c y → x = y := by
  have sym : ∀ x y a b, colorTest N n x y a b = true → colorTest N n y x b a = true := by
    simp only [colorTest,decide_eq_true_eq]
    exact fun x y _ _ h hx => (h (symm _ _ hx)).symm
  have avail : Available (colorTest N n) := by
    intro x s f
    have lt : ((N x).image f).card < Fintype.card (Fin (n+1)) :=
      by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (card_image_le.trans (deg x))
    obtain ⟨a,ha⟩ := Assign.fresh lt
    refine ⟨a,?_⟩
    intro y _
    simp only [colorTest,decide_eq_true_eq]
    exact fun hy he => ha (mem_image.mpr ⟨y,hy,he.symm⟩)
  intro c x y hy he
  by_contra hn
  have h := run_ok (colorTest N n) sym avail 0 x y hn
  exact of_decide_eq_true h hy he

theorem color_counts (n : ℕ) :
    (coloring N n).trials = Fintype.card O * (n+1) ∧
    (coloring N n).pairs ≤ Fintype.card O ^ 2 * (n+1) := by
  simpa [coloring] using counts (colorTest N n) 0

/-- Same specification as Assign.greedy; the witness is the scan output. -/
theorem greedy (symm : ∀ x y, y ∈ N x → x ∈ N y) (deg : ∀ x, (N x).card ≤ n) :
    ∃ color : O → Fin (n+1), ∀ x y, y ∈ N x → color x = color y → x = y :=
  ⟨(coloring N n).table,coloring_ok N symm deg⟩
end Colors

section Permutations
variable {q k : ℕ} {T : Type}

/-- Compare the two induced orders on a prescribed subset. -/
def sameTest (p r : OrderOf q) (s : Finset (Fin q)) :=
  univ.toList.all fun a : Fin q => univ.toList.all fun b : Fin q =>
    decide (a ∈ s → b ∈ s → (p a < p b ↔ r a < r b))

lemma sameTest_iff (p r : OrderOf q) (s : Finset (Fin q)) :
    sameTest p r s = true ↔ Same p r s := by
  simp only [sameTest,List.all_eq_true,mem_toList,mem_univ,forall_const,decide_eq_true_eq,Same]
  exact ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩

/-- Scan all 2^q subsets, checking the defining condition on each one. -/
def apartTest (k : ℕ) (p r : OrderOf q) :=
  (univ : Finset (Fin q)).powerset.toList.all fun s =>
    decide (sameTest p r s = true → s.card < k)

theorem apartTest_iff (p r : OrderOf q) :
    apartTest k p r = true ↔ Apart k p r := by
  simp [apartTest,List.all_eq_true,sameTest_iff,Apart,imp_iff_not_or]

def codeTest (k q : ℕ) : Test T (OrderOf q) :=
  fun _ _ p r => apartTest k p r

lemma codeSym : ∀ x y : T, ∀ p r : OrderOf q,
    codeTest k q x y p r = true → codeTest k q y x r p = true := by
  intro x y p r h
  apply (apartTest_iff _ _).mpr
  intro s hs
  exact (apartTest_iff _ _).mp h s fun a ha b hb => (hs a ha b hb).symm

variable [Fintype T]

def codes (T : Type) [Fintype T] (k q : ℕ) := run (codeTest (T := T) k q) 1

theorem codes_ok (h : Fintype.card T * q.choose k < k.factorial) :
    let f := (codes T k q).table
    ∀ x y, x ≠ y → Apart k (f x) (f y) := by
  have avail : Available (codeTest (T := T) k q) := by
    intro x s f
    obtain ⟨r,hr⟩ := Code.fresh (s.image f) (k := k)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_image_le.trans (card_le_univ _))) h)
    refine ⟨r,fun y hy => codeSym y x _ _ ?_⟩
    exact apartTest_iff _ _ |>.mpr (hr _ (mem_image_of_mem f hy))
  intro f x y hne
  exact (apartTest_iff _ _).mp (run_ok _ codeSym avail 1 x y hne)

/-- Same specification as Code.family; no search over entire codebooks. -/
theorem family (h : Fintype.card T * q.choose k < k.factorial) :
    ∃ code : T → OrderOf q, ∀ x y, x ≠ y → Apart k (code x) (code y) :=
  ⟨(codes T k q).table,codes_ok h⟩

def subsetChecks (T : Type) [Fintype T] (k q : ℕ) :=
  (codes T k q).pairs * ((univ : Finset (Fin q)).powerset.toList.length)

def orderChecks (T : Type) [Fintype T] (k q : ℕ) :=
  subsetChecks T k q * (univ : Finset (Fin q)).toList.length ^ 2

/-- K q! candidate scans and at most K² q! 2^q q² relative-order checks.
Also count subsets separately to retain a meaningful bound when q = 0. -/
theorem code_counts (T : Type) [Fintype T] (k q : ℕ) :
    let K := Fintype.card T
    (codes T k q).trials = K * q.factorial ∧
    (codes T k q).pairs ≤ K^2 * q.factorial ∧
    subsetChecks T k q ≤ K^2 * q.factorial * 2^q ∧
    orderChecks T k q ≤ K^2 * q.factorial * 2^q * q^2 := by
  have h := counts (codeTest (T := T) k q) 1
  simp only [OrderOf,Fintype.card_perm,Fintype.card_fin] at h
  refine ⟨h.1,h.2,?_,?_⟩
  · simpa only [subsetChecks,codes,length_toList,card_powerset,card_univ,Fintype.card_fin]
      using Nat.mul_le_mul_right (2^q) h.2
  · simpa only [orderChecks,subsetChecks,codes,length_toList,card_powerset,card_univ,Fintype.card_fin]
      using Nat.mul_le_mul_right (q^2) (Nat.mul_le_mul_right (2^q) h.2)

lemma subsets_vs_factorial (q : ℕ) : 2^q ≤ 2*q.factorial := by
  induction q with
  | zero => decide
  | succ q ih =>
    cases q with
    | zero => decide
    | succ q =>
      rw [pow_succ, Nat.factorial_succ (q+1)]
      apply (Nat.mul_le_mul_right 2 ih).trans
      rw [mul_assoc,mul_comm _ 2]
      nlinarith

theorem covered_by_pool (M T₀ D q K : ℕ) :
    K^2 * q.factorial * 2^q * q^2 ≤ 2 * Size.pool M T₀ D q K ^ 6 := by
  let P := Size.pool M T₀ D q K
  obtain ⟨_,_,_,_,hf,hK⟩ := Size.covers M T₀ D q K
  have hq : q ≤ P := (Nat.self_le_factorial q).trans hf
  have h2 : 2^q ≤ 2*P := (subsets_vs_factorial q).trans (Nat.mul_le_mul_left _ hf)
  calc
    _ ≤ P^2 * P * (2*P) * P^2 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hK 2) hf) h2)
      (Nat.pow_le_pow_left hq 2)
    _ = _ := by unfold P; ring

end Permutations
end
end JS.Greedy
