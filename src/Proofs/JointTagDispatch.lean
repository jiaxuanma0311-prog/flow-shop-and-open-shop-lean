import JointTagResult
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
open Closing Closing.Codec Closing.FromSAT FlowShop.Game.Projection.Bundle.Apply Traversal
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 3000

/-- A single input format for a circuit unrolling. For reductions the
payload includes both the SAT instance and the advice. No test of the
universal goodness property is used by the reader. -/
def dispatch (S : Format) (test : ℕ → Bits → Bits → Bool)
    (solve : ℕ → Bits → Bits → Bool) : Bits → Bool
  | [] => false
  | tag :: xs =>
    match Codec.count xs with
    | none => false
    | some (n,payload) =>
      if tag then
        if payload.length = S.tables n + S.proofs n then
          test n (payload.take (S.tables n)) (payload.drop (S.tables n))
        else false
      else
        if payload.length = n + S.tables (Prime.Search.rowIndex n) then
          solve n (payload.take n) (payload.drop n)
        else false

variable {S : Format} {test solve : ℕ → Bits → Bits → Bool}
    {i : ℕ} {x y : Bits}

theorem dispatch_test (hx : x.length = S.tables i) (hy : y.length = S.proofs i) :
    dispatch S test solve (word true i x y) = test i x y := by
  have h : (x++y).length = S.tables i + S.proofs i := by rw [List.length_append,hx,hy]
  simp only [word,List.cons_append,List.append_assoc,dispatch,Codec.count_ok,
    h,↓reduceIte]
  rw [←hx,List.take_left,List.drop_left]

theorem dispatch_solve (hx : x.length = i) (hy : y.length = S.tables (Prime.row i)) :
    dispatch S test solve (word false i [] (x++y)) = solve i x y := by
  have h : (x++y).length = i + S.tables (Prime.Search.rowIndex i) := by
    rw [List.length_append,hx,hy,(Prime.Search.query i).2.1]
  simp only [word,List.append_nil,List.cons_append,List.append_assoc,dispatch,Codec.count_ok,
    Bool.false_eq_true,h,↓reduceIte]
  rw [←hx,List.take_left,List.drop_left]

def ValidTable (S : Format) (test : ℕ → Bits → Bits → Bool) (i : ℕ) (x : Bits) :=
  x.length = S.tables i ∧ ¬ ∃ y : Bits, y.length = S.proofs i ∧ test i x y = true

theorem cases_iff :
    Accepts S (dispatch S test solve) i x ↔ ValidTable S test i x := by
  apply and_congr_right
  intro hx
  apply not_congr
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  rw [dispatch_test hx hy]

end
end SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
