import RunFlowOutput
import RunFlowData

/-! The input order of a batch cannot affect its colors. The same
    job and position tie break is used in both sorts. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


variable {t : Op s → ℕ}

theorem sort_pieces (q : Frame) (xs : List (Op s)) (h : xs.Perm (short t q).toList) :
    (keySort leftKey xs).1 = (piecesOf t q).1 := by
  obtain ⟨px,inc,_⟩ := sorted_cost leftKey xs
  obtain ⟨py,sorted,_⟩ := sorted_cost leftKey (short t q).toList
  exact unique (key_inj (fun x : Op s => s.m - (v x).first)) inc sorted
    ((px.trans h).trans py.symm)

theorem read_color (h : (build s).Certificate t) (q : Frame) :
    (paintLoop (piecesOf t q).1).1 = (selected h).f q :=
  (paint_loop _ _ le_rfl).1

theorem read_address {i j : ℕ} (hi : i < s.m) (hj : j < s.n) (hp : 0 < s.p i j) :
    ∃! u : Fin ((build s).n ⟨j,hj⟩), idx s j u.val = owner s j i := by
  refine ⟨ix hi hj hp,index_key hi hj hp,?_⟩
  intro u eq
  have lt := idx_order (s:=s) (j:=j) u.isLt (ix hi hj hp).isLt
  have gt := idx_order (s:=s) (j:=j) (ix hi hj hp).isLt u.isLt
  rw [eq,index_key] at lt gt
  exact Fin.ext (by omega)

/-- Distinct frame pairs can be collected by comparing each candidate
    with all earlier pairs. For each frame another pass selects its
    pieces and tests shortness. Ten operations per piece cover ceiling
    division and tie keys. Twenty per frame cover its rank, span, length,
    round spacing and the running sum of lengths. -/
def frameCost (t : Op s → ℕ) :=
  let n := Fintype.card (Op s)
  2*n*n + 3*n*(frames t).card + 10*n + 20*(frames t).card

theorem frame_cost (t : Op s → ℕ) (hn : 0 < s.n) :
    frameCost t ≤ 35*(s.n*s.m)^2 := by
  let N := s.n*s.m
  have a := op_count s
  have b := frames_le t
  have n := Nat.le_mul_of_pos_left N (show 0 < N from Nat.mul_pos hn s.pos)
  have x := Nat.mul_le_mul a a
  have y := Nat.mul_le_mul a b
  unfold frameCost
  dsimp only
  unfold N at n
  nlinarith


end
end FlowShop.RunFlow

