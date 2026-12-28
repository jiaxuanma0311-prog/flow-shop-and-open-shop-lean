import CheckWorkIndex
import CheckWorkOps

namespace SharpFlow.Advice.Eliminate.CheckWork

theorem total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ j : Fin n, f j.val :=
  List.sum_ofFn

def addr (n r j : ℕ) := j + n*r
def missing (d n : ℕ) (x : Bits) : ℕ :=
  total d fun r => if total n (fun j => input x (addr n r j)) = 1 then 0 else 1

variable {d n : ℕ}

def Stores (x : Bits) (f : Fin d → Fin n) : Prop :=
  ∀ (r : Fin d) (j : Fin n), input x (addr n r j) = if j = f r then 1 else 0

theorem guard_iff (d n : ℕ) (x : Bits) :
    missing d n x = 0 ↔ ∃ f : Fin d → Fin n, Stores x f := by
  simp only [missing,total_eq,Finset.sum_eq_zero_iff,Finset.mem_univ,forall_true_left,
    ite_eq_left_iff,one_ne_zero,imp_false,not_not]
  constructor
  · intro h
    have each (r : Fin d) : ∃ a : Fin n, ∀ j : Fin n,
        input x (addr n r j) = if j = a then 1 else 0 := by
      let s := Finset.univ.filter (fun j : Fin n => atBit x (addr n r j) = true)
      have hs : s.card = 1 := by simpa only [input,Finset.sum_boole,Nat.cast_id,s] using h r
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hs
      refine ⟨a,fun j => ?_⟩
      have hj : atBit x (addr n r j) = true ↔ j = a := by
        simpa only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using
          (show j ∈ s ↔ j ∈ ({a} : Finset (Fin n)) by rw [ha])
      simp only [input,hj]
    exact Classical.axiomOfChoice each
  · rintro ⟨f,h⟩ r
    simp [h r]

def pack (f : Fin d → Fin n) : Bits :=
  List.ofFn fun p : Fin (d*n) =>
    let t := finProdFinEquiv.symm p
    decide (t.2 = f t.1)

@[simp] theorem pack_len (f : Fin d → Fin n) : (pack f).length = d*n := by simp [pack]

theorem stores_pack (f : Fin d → Fin n) (tail : Bits) : Stores (pack f ++ tail) f := by
  intro r j
  have h : addr n r j < d*n := (pair r j).isLt
  rw [input,atBit,List.getElem?_append_left (by rw [pack_len]; exact h),pack,
    List.getElem?_ofFn,dif_pos h]
  have v : (⟨addr n r j,h⟩ : Fin (d*n)) = finProdFinEquiv (r,j) := rfl
  simp [v]

theorem stores_pick {f : Fin d → Fin n} {x : Bits} (h : Stores x f)
    (r : Fin d) (g : ℕ → ℕ) :
    total n (fun j => input x (addr n r j) * g j) = g (f r) := by
  rw [total_eq]
  simp [h r,ite_mul]

abbrev Letters (i : ℕ) := Fin (R i * W i) → Fin (A i)
abbrev Dest (i : ℕ) := Fin (numT i + 1) → Fin (Q i)

def endBits (i : ℕ) (w : Bits) (q : Fin (Q i)) :=
  atBit w ((numT i+1)*Q i + q.val)

def evidence (i : ℕ) (g : Dest i) (acc : Fin (Q i) → Bool) :=
  pack g ++ List.ofFn acc

theorem evidence_spec (i : ℕ) (g : Dest i) (acc : Fin (Q i) → Bool) :
    (evidence i g acc).length = numY i ∧ Stores (evidence i g acc) g ∧
    endBits i (evidence i g acc) = acc := by
  refine ⟨by rw [evidence,List.length_append,pack_len,List.length_ofFn,numY],stores_pack _ _,?_⟩
  funext q
  rw [endBits,evidence,atBit,List.getElem?_append_right (by rw [pack_len]; exact Nat.le_add_right _ _),
    pack_len,Nat.add_sub_cancel_left,List.getElem?_ofFn,dif_pos q.isLt]
  rfl

end SharpFlow.Advice.Eliminate.CheckWork
