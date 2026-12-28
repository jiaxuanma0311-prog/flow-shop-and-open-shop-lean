import RunFlowOracle

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


variable {ω M : ℝ}

/-- Steps descend through the H reserved levels. Only the updated
    flags are stored. Earlier signs are never recomputed. -/
def loop (s : Shop) (o : Oracle ω M) : ℕ → Signs s
  | 0 => fun _ _ _ => false
  | n+1 =>
    let f := loop s o n
    let j := (build s).H-n
    let z := (call o j ((build s).clk f j)).1
    fun a L b =>
      if L = j then
        if hb : b < columns ((build s).e a) j ((build s).n a) then z ⟨a,⟨b,hb⟩⟩ else false
      else f a L b

def finalSigns (s : Shop) (o : Oracle ω M) := loop s o (build s).H

theorem calls_agree (s : Shop) (o : Oracle ω M) (L : ℕ) (lo : 0 < L) (hi : L ≤ (build s).H) :
    (build s).flags (finalSigns s o) L =
      (call o L ((build s).clk (finalSigns s o) L)).1 := by
  let p := build s
  have aux (n : ℕ) (hn : n ≤ p.H) :
      ∀ j, p.H-n < j → j ≤ p.H →
        p.flags (loop s o n) j = (call o j (p.clk (loop s o n) j)).1 := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro j low high
      have le : p.H-n ≤ j := by omega
      have eq : p.clk (loop s o (n+1)) j = p.clk (loop s o n) j := by
        funext u
        apply causal
        intro k hk _ b
        simp only [loop,if_neg (show k ≠ (build s).H-n by change k ≠ p.H-n;omega)]
      rw [eq]
      rcases le.eq_or_lt with e|lt
      · subst j
        funext u
        simp only [Paths.flags,loop,ite_true,dif_pos u.2.isLt,p]
      · have ne : j ≠ (build s).H-n := lt.ne'
        apply Eq.trans _ (ih (by omega) j lt high)
        funext u
        simp only [Paths.flags,loop,if_neg ne]
  exact aux p.H le_rfl L (by simpa using lo) hi

theorem refined_rows {k L : ℕ} (o : Oracle ω M) (hk : k < L)
    (hi : L ≤ (build s).H) (x : Fin s.m) :
    let p := build s
    let f := finalSigns s o
    let w := p.classW x k
    let t := p.clk f L
    Rows w t (greedy w (key t) (L-k) p.R)
      (fun u => p.flags f L (p.group L u)) (L-k) p.R := by
  intro p f w t
  have h := signed o L t k hk x
  rw [← calls_agree s o L (by omega) hi] at h
  have a := greedy_rows (by omega : 0 < L-k) p.pos (p.small (valid s) x k) h
  exact ⟨fun i j lt => a.sorted i j (key_lt lt),a.upper,a.full,a.sign⟩

theorem certificate (s : Shop) (o : Oracle ω M) :
    (build s).Certificate ((build s).clk (finalSigns s o) 0) := by
  let p := build s
  let ok := valid s
  let f := finalSigns s o
  refine ⟨fun u => (horizon (ok.load u.1) (f u.1) 0 u.2.isLt).le,
    fun j _ _ lt => stamp_order (p.e j) (f j) p.H lt,
    p.stamp_keys ok f,p.few_stamps ok f,?_⟩
  intro x k z
  by_cases h : k ≤ p.H
  · exact dyadic_batch h (p.classW x k) p.R (p.clk f)
      (fun j u => p.flags f j (p.group j u))
      (fun j => greedy (p.classW x k) (key (p.clk f j)) (j-k) p.R)
      (p.capacity ok x k) (p.moves f)
      (fun _ lt le => refined_rows o lt le x) z
  · have zero (u : Op s) : (build s).classW x k u = 0 := by
      have ne : p.expn u ≠ k := fun e => h (e ▸ p.exp_le ok u)
      exact if_neg ne
    simp [batch,zero]

end
end FlowShop.RunFlow

