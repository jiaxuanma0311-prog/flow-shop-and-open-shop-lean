import CubicIndex
namespace FlowShop.Cubic
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {s : Shop} {ω M : ℝ}

/-- The storage is a zeroed live-row array. The row map is accessed
    only when the class is in range and the coefficient is nonzero.
    Twelve operations cover the two tests, indexed reads, weight lookup,
    multiplication, addition and write, including index maintenance. -/
def push (L : ℕ) (t : Op s → ℕ) : List (Visit s) → (Pos s → ℚ) × ℕ
  | [] => (fun _ => 0,0)
  | u::xs =>
    let m := push L t xs
    if active L u then
      let a := dest L t u
      (Function.update m.1 a (m.1 a + value L u),m.2+12)
    else (m.1,m.2+4)

def delta (L : ℕ) (t : Op s → ℕ) (u : Visit s) (a : Pos s) :=
  if active L u ∧ dest L t u = a then value L u else 0

theorem push_cost (L : ℕ) (t : Op s → ℕ) (xs : List (Visit s)) :
    (push L t xs).2 ≤ 12*xs.length := by
  induction xs with
  | nil => simp [push]
  | cons u xs ih =>
    rw [push,List.length_cons]
    dsimp only
    split <;> dsimp only <;> omega

theorem push_value (L : ℕ) (t : Op s → ℕ) (xs : List (Visit s)) (hs : xs.Nodup)
    (a : Pos s) :
    (push L t xs).1 a = ∑ u ∈ xs.toFinset, delta L t u a := by
  induction xs with
  | nil => simp [push]
  | cons u xs ih =>
    have nd := List.nodup_cons.mp hs
    have absent : u ∉ xs.toFinset := by simpa using nd.1
    rw [List.toFinset_cons,sum_insert absent,←ih nd.2,push]
    by_cases test : active L u
    · by_cases e : dest L t u = a
      · subst a
        simp [test,delta,add_comm]
      · simp [test,delta,e,Ne.symm e]
    · simp [test,delta]

def sweep (L : ℕ) (t : Op s → ℕ) := push L t (univ : Finset (Visit s)).toList

theorem sweep_value (L : ℕ) (t : Op s → ℕ) (a : Pos s) :
    (sweep L t).1 a = ∑ u : Visit s, delta L t u a := by
  rw [sweep,push_value _ _ _ (nodup_toList _)]
  simp

theorem sweep_cost (L : ℕ) (t : Op s → ℕ) :
    (sweep L t).2 ≤ 12 * (Fintype.card (Op s) * s.m) := by
  have p := push_cost L t (univ : Finset (Visit s)).toList
  rw [length_toList,card_univ,Fintype.card_prod,Fintype.card_fin] at p
  exact p

end
end FlowShop.Cubic

