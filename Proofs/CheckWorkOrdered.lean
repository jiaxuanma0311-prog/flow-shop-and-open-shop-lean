import CheckWorkFinal

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Seed Seed.Existence
set_option exponentiation.threshold 3000
set_option maxRecDepth 2600
set_option maxHeartbeats 300000

/-- One entry, fetched directly from the new string with no reference
to the old encoding. The index environment consists of row, column. -/
def fetch : Code := .sum dA (.op .mul
  (.bit false (Build.index dA (Build.index dW (.idx 1) (.idx 2)) (.idx 0)))
  (.idx 0))

def raw (i : ℕ) (x : Bits) (r k : ℕ) := fetch.eval i x [] [r,k]

theorem raw_eq {i : ℕ} {x : Bits} {f : Letters i} (hf : Stores x f)
    (r : Fin (R i)) (k : Fin (W i)) :
    raw i x r k = (f (pair r k)).val := by
  rw [raw,fetch,Code.eval,dimA]
  refine Eq.trans ?_ (stores_pick hf (pair r k) (fun j => j))
  apply congrArg (total (A i))
  funext a
  change input x (addr (dA.val i) (addr (W i) r k) a) * a = _
  rw [dimA]
  rfl

theorem a_pos (i : ℕ) : 0 < A i := by unfold A; positivity

def ordered (i : ℕ) (x : Bits) (r : Fin (R i)) (k : Fin (W i)) :
    Joint.Forest.Toss 26 × Joint.Forest.PortString (i+2) :=
  let j := raw i x r k
  (letterIndex i).symm (if h : j < A i then ⟨j,h⟩ else ⟨0,a_pos i⟩)

theorem ordered_eq {i : ℕ} {x : Bits} {f : Letters i} (hf : Stores x f)
    (r : Fin (R i)) (k : Fin (W i)) :
    ordered i x r k = (letterIndex i).symm (f (pair r k)) := by
  simp only [ordered,raw_eq hf,dif_pos (Fin.isLt _)]

theorem permute {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {t : X → ℕ → Z} {s : Y → ℕ → Z} {n q : ℕ} {δ : ℝ}
    (e : Y ≃ X) (h : good t n q δ)
    (same : ∀ y, ∀ k < n, s y k = t (e y) k) : good s n q δ := by
  intro V _ size p a
  have prev := h V size p a
  rw [mean_equiv e] at prev
  have eq : (fun y => onRow p (s y) n a) =
      (fun y => onRow p (t (e y)) n a) := funext fun y =>
    row_ext p _ _ n (same y) a
  rw [eq]
  exact prev

/-- An arbitrary row numbering may be used by the forward traversal.
Its default letter after the last position is irrelevant. -/
theorem ordered_good {i : ℕ} {x : Bits} (hx : valid i x)
    {Y : Type} [Fintype Y] (e : Y ≃ Fin (R i))
    (t : Y → ℕ → (S i).A)
    (ht : ∀ y, ∀ k : Fin (W i), t y k.val = ordered i x (e y) k) :
    good t (W i) (Q i) (1/((i+2:ℕ):ℝ)^110) := by
  obtain ⟨f,hf,ok⟩ := (check_complete i x).mp hx
  refine permute (t:=(S i).table (oldX i f)) (e.trans (rowIndex i).symm) ok ?_
  intro y k hk
  rw [ht y ⟨k,hk⟩,ordered_eq hf,read_old i f _ ⟨k,hk⟩,symbol,Equiv.trans_apply,
    Equiv.apply_symm_apply]

end SharpFlow.Advice.Eliminate.CheckWork
