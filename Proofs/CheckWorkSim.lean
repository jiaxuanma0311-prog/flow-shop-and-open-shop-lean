import CheckWorkOnto

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths.Seed.Existence Sampling
set_option exponentiation.threshold 3000
set_option maxRecDepth 1400
set_option maxHeartbeats 220000

variable {i : ℕ} {x w : Bits} {f : Letters i} {g : Dest i}

theorem simulated (hf : Stores x f) (hg : Stores w g)
    (r : Rows (i+2) 819) (n : ℕ) (hn : n ≤ W i) (q : Fin (Q i)) :
    entry i w (rowMask i x (rowIndex i r)) n q =
    runBit (machine (desc i g (endBits i w))) ((S i).table (oldX i f) r) n q := by
  induction n generalizing q with
  | zero => rw [entry,layer_zero,runBit]; rfl
  | succ n ih =>
    let k : Fin (W i) := ⟨n,hn⟩
    let b := f (pair (rowIndex i r) k)
    have pick (a : Fin (A i)) : rowMask i x (rowIndex i r) n a =
        if a = b then 1 else 0 := hf (pair (rowIndex i r) k) a
    rw [next hg _ k,runBit,read_old i f r k]
    refine (select (fun a : Fin (A i) => rowMask i x (rowIndex i r) n a) b
      (fun a => entry i w (rowMask i x (rowIndex i r)) n (jump i g k q a)) pick).trans ?_
    rw [ih (by omega)]
    have st : (machine (desc i g (endBits i w))).step n q (symbol i f r k) =
        jump i g k q b := by
      simp only [machine,dif_pos (show n < (S i).W from hn),desc,symbol,
        Equiv.apply_symm_apply]
      rfl
    rw [st]

theorem test_iff (hf : Stores x f) (hg : Stores w g) :
    test i x w = true ↔
      rejects ((S i).table (oldX i f)) (i+2) (desc i g (endBits i w)) := by
  let d := desc i g (endBits i w)
  have pc : freshCount i w = ways (machine d) (S i).W d.1 :=
    (at_start hg _).trans (independent hg _ le_rfl _)
  have hr : hitCount i x w = hits ((S i).table (oldX i f)) (machine d) (S i).W d.1 := by
    unfold hitCount hits
    refine (total_eq _ _).trans ?_
    symm
    apply Fintype.sum_equiv (rowIndex i)
    exact fun r => ((at_start hg _).trans (simulated hf hg r _ le_rfl _)).symm
  rw [test,decide_eq_true_eq,pc,hr,rejects,cardA,cardR]
  rfl

end SharpFlow.Advice.Eliminate.CheckWork



