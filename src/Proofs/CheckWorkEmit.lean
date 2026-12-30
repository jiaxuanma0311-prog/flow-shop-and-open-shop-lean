import CheckWorkRead

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths.Joint Forest Preorder
set_option exponentiation.threshold 3000
set_option maxHeartbeats 300000
set_option maxRecDepth 2200

def branch (v : ℕ) : Bool × Bool :=
  if v < 2^25 then (true,false)
  else if v < 2^26-1 then (false,true)
  else (true,true)

theorem branch_index (s : Toss 26) :
    branch (coinIndex s).val = pick (2^25) s := by
  rcases s with a | b | t
  · change branch a.val = (true,false)
    rw [branch,if_pos a.isLt]
  · change branch (2^25 + b.val) = (false,true)
    have h : b.val < 2^25 - 1 := b.isLt
    rw [branch,if_neg (by omega),if_pos (by omega)]
  · change branch (2^25 + (2^25-1 + 0)) = (true,true)
    decide

def expand (i a : ℕ) :=
  (branch (a / radix i), List.ofFn (fun j : Fin (turns (i+2)) =>
    (a % radix i / (2^13)^j.val) % (2^13)))

theorem expand_eq (i : ℕ) (a : Fin (A i)) :
    expand i a = (pick (2^25) ((letterIndex i).symm a).1,
      List.ofFn fun j => (((letterIndex i).symm a).2 j).val) := by
  apply Prod.ext
  · change branch (a.val / radix i) = _
    rw [←branch_number,branch_index]
  · rfl

/-- Read each coordinate once. The range check is performed before
digit extraction so even malformed strings use bounded operands. -/
def material (i : ℕ) (x : Bits) :=
  List.ofFn fun r : Fin (R i) => List.ofFn fun k : Fin (W i) =>
    let a := raw i x r k
    expand i (if a < A i then a else 0)

theorem material_eq (i : ℕ) (x : Bits) :
    material i x = List.ofFn fun r : Fin (R i) => List.ofFn fun k : Fin (W i) =>
      (pick (2^25) (ordered i x r k).1, List.ofFn fun j => ((ordered i x r k).2 j).val) := by
  unfold material
  apply congrArg List.ofFn
  funext r
  apply congrArg List.ofFn
  funext k
  by_cases h : raw i x r k < A i
  · simp only [ordered,h,if_true,dif_pos]
    exact expand_eq i ⟨_,h⟩
  · simp only [ordered,h,if_false,dif_neg]
    exact expand_eq i ⟨0,a_pos i⟩

def materialTime (i : ℕ) (x : Bits) :=
  4 + total (R i) (fun r => 4 + total (W i) (fun k =>
    (fetch.steps i x [] [r,k]+4)*(16 * fetchBits i ^ 2) + unpackFee i + 16))

theorem material_bound (i : ℕ) (x : Bits) (hx : x.length = numX i) :
    materialTime i x ≤ emitFee i := by
  have h : 4 ≤ fetchCharge i + unpackFee i + 16 := by omega
  apply loop_le _ _ _ (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  intro r hr
  apply loop_le _ _ _ h
  intro k hk
  exact Nat.add_le_add_right (Nat.add_le_add_right (fetch_bound i x hx ⟨r,hr⟩ ⟨k,hk⟩).2 _) _

theorem material_poly : ∃ c : ℕ, ∀ (i : ℕ) (x : Bits), x.length = numX i →
    materialTime i x ≤ (i+2)^c := by
  obtain ⟨c,h⟩ := emit_small
  exact ⟨c,fun i x hx => (material_bound i x hx).trans (h i)⟩

#print axioms material_eq
#print axioms material_poly
end SharpFlow.Advice.Eliminate.CheckWork
