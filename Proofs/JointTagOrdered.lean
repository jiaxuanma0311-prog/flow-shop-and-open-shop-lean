import PathWorkInput
import CheckWorkBridge

namespace SharpFlow.Advice.Eliminate.Wiring
open CheckWork FlowShop.CurrentPaths Seed Seed.Existence
set_option exponentiation.threshold 3000
set_option maxHeartbeats 530000
set_option maxRecDepth 1500

def digit (i : ℕ) (x : Bits) (r : Fin (R i * W i)) : Fin (A i) :=
  let z := total (A i) fun j => input x (addr (A i) r j) * j
  if h : z < A i then ⟨z,h⟩ else ⟨0,by unfold A; positivity⟩

theorem digit_eq {i : ℕ} {x : Bits} {f : Letters i} (good : Stores x f)
    (r : Fin (R i * W i)) : digit i x r = f r := by
  have e := stores_pick good r id
  unfold digit
  simp only [id_eq] at e
  simp only [e, dif_pos (f r).isLt]

def ordered (i : ℕ) (x : Bits) : PathWork.Ordered 26 (i+2) :=
  fun w j => (letterIndex i).symm (digit i x (pair w j))

/-- The integer row conventions have opposite bit orders. The generator
can read the supplied array unchanged: reordering rows preserves the
average of every test, and the test never reads a padding symbol. -/
theorem average {A R Q : Type} [Fintype R] {W : ℕ} (p : Seed.Program A Q)
    (x : Q) (s t : R → ℕ → A) (e : R ≃ R)
    (same : ∀ r j, j < W → s r j = t (e r) j) :
    mean (fun i => onRow p (s i) W x) = mean (fun i => onRow p (t i) W x) := by
  unfold mean
  congr 1
  apply Fintype.sum_equiv e
  intro i
  suffices h : ∀ n ≤ W, ∀ y, onRow p (s i) n y = onRow p (t (e i)) n y from h W le_rfl x
  intro n
  induction n with
  | zero => intro _ y; rfl
  | succ n ih =>
    intro le y
    rw [onRow,onRow,same i n le]
    exact ih (by omega) _

theorem aligned {i : ℕ} {x : Bits} {f : Letters i} (st : Stores x f)
    (ok : (S i).goodTable (oldX i f)) :
    PathWork.Valid (PathWork.tableOf (ordered i x)) := by
  let e : Rows (i+2) 819 ≃ Rows (i+2) 819 :=
    (PathWork.endCode _).trans (rowIndex i).symm
  have same (r : Rows (i+2) 819) (j : ℕ) (hj : j < W i) :
      PathWork.tableOf (ordered i x) r j = (S i).table (oldX i f) (e r) j := by
    have h := read_old i f (e r) ⟨j,hj⟩
    rw [h]
    rw [PathWork.tableOf,dif_pos (show j < Joint.Preorder.width (i+2).log2 from hj),ordered,digit_eq st,symbol]
    change _ = (letterIndex i).symm (f (pair ((rowIndex i) ((rowIndex i).symm
      (PathWork.endCode _ r))) ⟨j,hj⟩))
    rw [Equiv.apply_symm_apply]
    rfl
  intro Q _ le p y
  exact (average (W:=W i) p y _ _ e same).trans_le (ok Q le p y)

theorem read_cost (i : ℕ) :
    R i * W i * A i ≤ (i+2)^2641 := (lengths i).1

end SharpFlow.Advice.Eliminate.Wiring
