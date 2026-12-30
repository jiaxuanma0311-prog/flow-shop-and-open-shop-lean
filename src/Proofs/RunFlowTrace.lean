import RunFlowFinal

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


open FlowShop
variable {ω M : ℝ}

/-- No sign history or lookahead is needed by the scheduling loop.
    Its state is the current start vector and the accumulated external
    operation count. A matrix is evaluated just once, then its reply
    supplies all moves and the new charge. -/
def simulate (s : Shop) (o : Oracle ω M) : ℕ → (Op s → ℕ) × ℕ
  | 0 => ((build s).clk (fun _ _ _ => false) (build s).H,0)
  | n+1 =>
    let a := simulate s o n
    if hi : n < (build s).H then
      let j := (build s).H - (n+1)
      let l : Round s := ⟨j,by unfold j;omega⟩
      let response := o.solve _ _ (fun r u => (cell s l a.1 r u).1)
      ((fun u => a.1 u + if response.1 ((build s).group (j+1) u) then 2^j else 0),
        a.2+response.2)
    else a

def fee (s : Shop) (o : Oracle ω M) (j : ℕ) :=
  (call o (j+1) ((build s).clk (finalSigns s o) (j+1))).2

theorem trace (s : Shop) (o : Oracle ω M) (n : ℕ) (hn : n ≤ (build s).H) :
    (simulate s o n).1 = (build s).clk (finalSigns s o) ((build s).H-n) ∧
    (simulate s o n).2 + (∑ j ∈ range ((build s).H-n), fee s o j) =
      ∑ l, charges s o l := by
  induction n with
  | zero =>
    rw [simulate,Nat.sub_zero]
    constructor
    · funext u
      apply causal
      intro j lt le _
      omega
    · rw [←Fin.sum_univ_eq_sum_range (fee s o),Nat.zero_add]
      rfl
  | succ n ih =>
    obtain ⟨times,w⟩ := ih (by omega)
    let j := (build s).H-(n+1)
    have hj : j < (build s).H := by unfold j;omega
    let l : Round s := ⟨j,hj⟩
    have q : (build s).H-n = j+1 := by unfold j;omega
    rw [q] at times w
    have clockEq : (simulate s o n).1 = clock s o l := times
    have answer := same_call s o l
    rw [simulate,dif_pos (show n < (build s).H from hn)]
    dsimp only
    rw [clockEq,← answer]
    constructor
    · funext u
      exact ((build s).moves (finalSigns s o) j hj u).symm
    · change ((simulate s o n).2 + fee s o j) + (∑ k ∈ range j, fee s o k) = _
      rw [sum_range_succ] at w
      rw [add_assoc,add_comm (fee s o j)]
      exact w

def last (s : Shop) (o : Oracle ω M) := simulate s o (build s).H

theorem finish (s : Shop) (o : Oracle ω M) :
    (last s o).1 = resultClock s o ∧ (last s o).2 = ∑ l, charges s o l := by
  simpa only [last,resultClock,Nat.sub_self,range_zero,sum_empty,Nat.add_zero]
    using trace s o (build s).H le_rfl

theorem certified (s : Shop) (o : Oracle ω M) : (build s).Certificate (last s o).1 := by
  rw [(finish s o).1]
  exact certificate s o

theorem direct (s : Shop) (o : Oracle ω M) :
    answers (selected (certified s o)) = starts s o ∧
    internal s o + (last s o).2 = work s o := by
  constructor
  · have transport {a b : Op s → ℕ} (e : a=b)
        (ha : (build s).Certificate a) (hb : (build s).Certificate b) :
        answers (selected ha) = answers (selected hb) := by
      subst b; rfl
    exact transport (finish s o).1 _ _
  · rw [(finish s o).2];rfl

end
end FlowShop.RunFlow

