import CubicDelta
namespace FlowShop.Cubic
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {s : Shop} {ω M : ℝ}

/-- Nonzero entries are added directly to the table. Empty rows keep
    the same indices as before, preserving the oracle input exactly. -/
def iterate (s : Shop) (o : Oracle ω M) : ℕ → (Op s → ℕ) × ℕ
  | 0 => ((build s).clk (fun _ _ _ => false) (build s).H,0)
  | n+1 =>
    let a := iterate s o n
    if n < (build s).H then
      let j := (build s).H - (n+1)
      let response := o.solve _ _ (packed (j+1) a.1)
      ((fun u => a.1 u + if response.1 ((build s).group (j+1) u) then 2^j else 0),
        a.2+response.2)
    else a

theorem iterate_eq (s : Shop) (o : Oracle ω M) (n : ℕ) :
    iterate s o n = simulate s o n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate,simulate,ih]
    dsimp only
    by_cases h : n < (build s).H
    · rw [if_pos h,dif_pos h]
      let j := (build s).H-(n+1)
      let l : Round s := ⟨j,by unfold j;omega⟩
      have e : packed (j+1) (simulate s o n).1 =
          (fun r u => (cell s l (simulate s o n).1 r u).1) :=
        dense_eq s l _
      unfold j at e
      rw [e]
    · rw [if_neg h,dif_neg h]

theorem calls (s : Shop) (o : Oracle ω M) (l : Round s) :
    let t := (iterate s o ((build s).H-(l.val+1))).1
    (∀ r : (build s).Row (l.val+1), index r ∈ marked (l.val+1) t ↔
      tested (l.val+1) t r) ∧
    (∀ x u k i, (sorted t).1[i]? = some u → (build s).expn u = k →
      groupIndex (l.val+1) t x k i = ((build s).rows (l.val+1) (key t) x u).val) ∧
    ((build s).flags (finalSigns s o) (l.val+1), charges s o l) =
      o.solve _ _ (packed (l.val+1) t) := by
  dsimp only
  rw [iterate_eq,stage,dense_eq s l]
  exact ⟨fun r => (mark_live _ _ r).trans (test_rows _ _ r).symm,
    group_match _ _, same_call s o l⟩

def output (s : Shop) (o : Oracle ω M) := iterate s o (build s).H

theorem same_output (s : Shop) (o : Oracle ω M) : output s o = last s o :=
  iterate_eq s o _

theorem valid_output (s : Shop) (o : Oracle ω M) :
    (build s).Certificate (output s o).1 := by
  rw [same_output]
  exact certified s o

end
end FlowShop.Cubic

