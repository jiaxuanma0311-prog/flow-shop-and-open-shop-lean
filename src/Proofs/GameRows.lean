import GameSound
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Field.ZMod

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {K I J A : Type} [Field K]
abbrev Row (K A : Type) := Option A → K

noncomputable def column (d : A → K) : Row K A
  | none => 1
  | some i => d i

noncomputable def unitRow (i : Option A) : Row K A := fun j => if j = i then 1 else 0

variable [Fintype A]
noncomputable def eval (d : A → K) (r : Row K A) : K := ∑ i, r i * column d i

@[simp] theorem eval_unit (d : A → K) (i : Option A) :
    eval d (unitRow i) = column d i := by simp [eval,unitRow,ite_mul]
@[simp] theorem eval_add (d : A → K) (r t : Row K A) :
    eval d (r + t) = eval d r + eval d t := by simp [eval,add_mul,Finset.sum_add_distrib]
@[simp] theorem eval_sub (d : A → K) (r t : Row K A) :
    eval d (r - t) = eval d r - eval d t := by simp [eval,sub_mul,Finset.sum_sub_distrib]
@[simp] theorem eval_smul (d : A → K) (k : K) (r : Row K A) :
    eval d (k • r) = k * eval d r := by simp [eval,mul_assoc,mul_add,Finset.mul_sum]
@[simp] theorem eval_sum [Fintype J] (d : A → K) (r : J → Row K A) :
    eval d (∑ j, r j) = ∑ j, eval d (r j) := by
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simp [eval]
  | insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,eval_add,ih]

noncomputable def orthogonal (d : A → K) (W : Submodule K (Row K A)) := ∀ r ∈ W, eval d r = 0

theorem span_iff (d : A → K) (rows : Set (Row K A)) :
    orthogonal d (Submodule.span K rows) ↔ ∀ r ∈ rows, eval d r = 0 := by
  constructor
  · exact fun h r hr => h r (Submodule.subset_span hr)
  · intro h r hr
    induction hr using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => simp [eval]
    | add x y _ _ hx hy => simp [hx,hy]
    | smul a x _ hx => simp [hx]

section Encoding
variable [LinearOrder I] (o : I)

abbrev Slot := {p : I × I // p.1 ≤ p.2 ∧ p ≠ (o,o)} ⊕ I
noncomputable def hidx (i j : I) : Option (Slot o) :=
  if h : (min i j,max i j) = (o,o) then none
  else some (.inl ⟨(min i j,max i j),le_trans (min_le_left _ _) (le_max_left _ _),h⟩)
noncomputable def bidx (i : I) : Option (Slot o) := some (.inr i)
noncomputable def expand (d : Slot o → K) : Vector K I where
  H i j := column d (hidx o i j)
  b i := column d (bidx o i)

theorem expand_one (d : Slot o → K) : (expand o d).H o o = 1 := by
  simp [expand,hidx,column]
theorem expand_symm (d : Slot o → K) (i j : I) :
    (expand o d).H i j = (expand o d).H j i := by
  simp [expand,hidx,min_comm i j,max_comm i j]

noncomputable def pack (x : I → K) (xi : K) : Slot o → K
  | .inl p => x p.val.1 * x p.val.2
  | .inr i => xi * x i

theorem pack_H {x : I → K} (h : x o = 1) (xi : K) (i j : I) :
    (expand o (pack o x xi)).H i j = x i * x j := by
  have e : x (min i j) * x (max i j) = x i * x j := by
    rcases le_total i j with a|a
    · rw [min_eq_left a,max_eq_right a]
    · rw [min_eq_right a,max_eq_left a,mul_comm]
  rw [←e]
  unfold expand hidx
  dsimp only
  split
  · rename_i z
    obtain ⟨z₁,z₂⟩ := Prod.mk.inj z
    simp [column,z₁,z₂,h]
  · rfl

variable [Fintype J]
inductive Equation (C : Circuit I) (idx : J → I) (u : Seed K J) : Row K (Slot o) → Prop where
  | bit (i) : C.bit i →
    Equation C idx u (unitRow (hidx o i i) - unitRow (hidx o o i))
  | band (i j k) : C.band i j k →
    Equation C idx u (unitRow (hidx o o k) - unitRow (hidx o i j))
  | bnot (i j) : C.bnot i j →
    Equation C idx u (unitRow (hidx o o j) - (unitRow none - unitRow (hidx o o i)))
  | copy (i j) : C.copy i j →
    Equation C idx u (unitRow (hidx o o j) - unitRow (hidx o o i))
  | one (i) : C.one i →
    Equation C idx u (unitRow (hidx o o i) - unitRow none)
  | zero (i) : C.zero i →
    Equation C idx u (unitRow (hidx o o i))
  | linear (a : I) : Equation C idx u
    (u.1 • unitRow (hidx o a o) + (∑ j, u.2 j • unitRow (hidx o a (idx j))) + unitRow (bidx o a))

noncomputable def W (C : Circuit I) (idx : J → I) (u : Seed K J) :=
  Submodule.span K {r | Equation o C idx u r}

variable [Fintype I]
theorem slots : Fintype.card (Slot o) ≤ Fintype.card I ^ 2 + Fintype.card I := by
  unfold Slot
  rw [Fintype.card_sum,pow_two,←Fintype.card_prod]
  exact Nat.add_le_add_right (Fintype.card_subtype_le _) _

variable (d : Slot o → K) (C : Circuit I) (idx : J → I) (u : Seed K J)
@[simp] theorem eval_H (i j : I) : eval d (unitRow (hidx o i j)) = (expand o d).H i j :=
  eval_unit d _
@[simp] theorem eval_b (i : I) : eval d (unitRow (bidx o i)) = (expand o d).b i :=
  eval_unit d _
@[simp] theorem eval_one : eval d (unitRow none) = 1 := eval_unit d _
theorem eval_linear (a : I) :
    eval d (u.1 • unitRow (hidx o a o) +
      (∑ j, u.2 j • unitRow (hidx o a (idx j))) + unitRow (bidx o a)) = 0 ↔
    u.1 * (expand o d).H a o + dot ((expand o d).row idx a) u.2 = -(expand o d).b a := by
  simp only [eval_add,eval_sum,eval_smul,eval_H,eval_b,add_eq_zero_iff_eq_neg]
  simp only [dot,Vector.row,mul_comm (u.2 _)]

theorem accepted_iff :
    orthogonal d (W o C idx u) ↔ (expand o d).Test C o idx u := by
  rw [W,span_iff]
  constructor
  · intro p
    change ∀ r, Equation o C idx u r → eval d r = 0 at p
    refine ⟨⟨expand_one o d,expand_symm o d,?_,?_,?_,?_,?_,?_⟩,
      fun a => (eval_linear o d idx u a).mp (p _ (.linear a))⟩
    · intro i h
      simpa only [eval_sub,eval_H,sub_eq_zero] using p _ (.bit i h)
    · intro i j k h
      simpa only [eval_sub,eval_H,sub_eq_zero] using p _ (.band i j k h)
    · intro i j h
      simpa only [eval_sub,eval_H,eval_one,sub_eq_zero] using p _ (.bnot i j h)
    · intro i j h
      simpa only [eval_sub,eval_H,sub_eq_zero] using p _ (.copy i j h)
    · intro i h
      simpa only [eval_sub,eval_H,eval_one,sub_eq_zero] using p _ (.one i h)
    · intro i h
      simpa only [eval_H] using p _ (.zero i h)
  · intro p r hr
    change Equation o C idx u r at hr
    have ok := p.1.checks
    cases hr with
    | bit i h => simpa only [eval_sub,eval_H,sub_eq_zero] using ok.bit i h
    | band i j k h => simpa only [eval_sub,eval_H,sub_eq_zero] using ok.band i j k h
    | bnot i j h => simpa only [eval_sub,eval_H,eval_one,sub_eq_zero] using ok.bnot i j h
    | copy i j h => simpa only [eval_sub,eval_H,sub_eq_zero] using ok.copy i j h
    | one i h => simpa only [eval_sub,eval_H,eval_one,sub_eq_zero] using ok.one i h
    | zero i h => simpa only [eval_H] using ok.zero i h
    | linear a => exact (eval_linear o d idx u a).mpr (p.2 a)

theorem complete {x : I → K} (valid : Valid C o x) (xi : K) (offset : xi + lin (x ∘ idx) u = 0) :
    orthogonal (pack o x xi) (W o C idx u) := by
  rw [accepted_iff]
  have v := valid.1
  have h : (expand o (pack o x xi)).H = fun i j => x i*x j :=
    funext (fun _ => funext (fun _ => pack_H o v xi _ _))
  refine ⟨⟨expand_one _ _,expand_symm _ _,?_⟩,?_⟩
  · rw [h]
    simpa only [v,one_mul] using valid.2
  · intro a
    have prod : dot ((expand o (pack o x xi)).row idx a) u.2 = x a * dot (x ∘ idx) u.2 := by
      simp only [dot,Vector.row,h,mul_assoc,Finset.mul_sum,Function.comp_apply]
    rw [prod,h]
    change u.1 * (x a * x o) + x a * dot (x ∘ idx) u.2 = -(xi * x a)
    rw [v]
    unfold lin at offset
    linear_combination x a * offset

end Encoding
#print axioms accepted_iff
#print axioms complete

end
end FlowShop.Game
