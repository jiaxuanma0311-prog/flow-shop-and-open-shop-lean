import CheckWorkDP

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths.Seed.Existence Sampling
set_option exponentiation.threshold 3000
set_option maxRecDepth 1400
set_option maxHeartbeats 220000

variable {i : ℕ} {x w : Bits} {f : Letters i} {g : Dest i}

/-- The old encoding only occurs on the specification side. -/
def symbol (i : ℕ) (f : Letters i) (r : Rows (i+2) 819) (k : Fin (W i)) : (S i).A :=
  (letterIndex i).symm (f (pair (rowIndex i r) k))
noncomputable def oldX (i : ℕ) (f : Letters i) : Bits :=
  encodeMap (fun a : (S i).Addr => symbol i f a.1 a.2)
theorem oldX_ok (i : ℕ) (f : Letters i) :
    (oldX i f).length = (S i).bits ∧ (S i).clean (oldX i f) = true :=
  ⟨map_width (fun a : (S i).Addr => symbol i f a.1 a.2),
   exact_encoded (fun a : (S i).Addr => symbol i f a.1 a.2)⟩

theorem read_old (i : ℕ) (f : Letters i) (r : Rows (i+2) 819) (k : Fin (W i)) :
    (S i).table (oldX i f) r k = symbol i f r k := by
  rw [Shape.table,oldX,decode_encode,extend,dif_pos (show k.val < (S i).W from k.isLt)]
  rfl

def desc (i : ℕ) (g : Dest i) (acc : Fin (Q i) → Bool) : (S i).Desc :=
  ⟨g (Fin.last _),acc,fun k q a => jump i g k q (letterIndex i a)⟩

theorem independent (hg : Stores w g) (n : ℕ) (hn : n ≤ W i) (q : Fin (Q i)) :
    entry i w (fun _ _ => 1) n q =
    ways (machine (desc i g (endBits i w))) n q := by
  induction n generalizing q with
  | zero => rw [entry,layer_zero,ways]; rfl
  | succ n ih =>
    rw [next hg _ ⟨n,hn⟩,ways]
    symm
    apply Fintype.sum_equiv (letterIndex i)
    intro a
    rw [one_mul,ih (by omega)]
    simp only [machine,dif_pos (show n < (S i).W from hn),desc]

theorem select {m : ℕ} (p : Fin m → ℕ) (b : Fin m) (f : Fin m → ℕ)
    (h : ∀ a, p a = if a = b then 1 else 0) :
    (∑ a : Fin m, p a * f a) = f b := by simp [h,ite_mul]

end SharpFlow.Advice.Eliminate.CheckWork
