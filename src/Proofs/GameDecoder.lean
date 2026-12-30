import GameUniform

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {E Y X S L R : Type} [Fintype E] [Nonempty E] [Fintype R] [Nonempty R]
namespace Projection
variable (G : Projection E X Y L S)

def validHit (e : E) (a : L) (s : S) := G.valid (G.left e) a ∧ G.proj e a = s

def RobustSound (v : ℝ) := ∀ (a : X → L) (b : Y → S),
  avg (fun e => ind (G.validHit e (a (G.left e)) (b (G.right e)))) ≤ v

/- The composed acceptances are indexed by old edges and a common decoder
   seed. Lists may be padded by repeated or invalid labels. -/
theorem recovery {t : ℕ} {v eps : ℝ} (h : G.RobustSound v)
    (list : X → Fin t → L) (common : R → Y → S)
    (accept : R → E → ℝ) (unit : ∀ r e, accept r e ≤ 1)
    (bad : avg (fun r => avg (fun e => accept r e * ind
      (¬ ∃ k, G.validHit e (list (G.left e) k) (common r (G.right e))))) ≤ eps) :
    avg (fun r => avg (accept r)) ≤ eps + t * v := by
  let f (r : R) (e : E) (k : Fin t) :=
    G.validHit e (list (G.left e) k) (common r (G.right e))
  have row (r : R) (e : E) : accept r e ≤ accept r e * ind (¬ ∃ k, f r e k) +
      ∑ k, ind (f r e k) := by
    by_cases a : ∃ k, f r e k
    · rw [show ind (¬ ∃ k, f r e k) = 0 by simp [ind,a],mul_zero,zero_add]
      obtain ⟨k,hk⟩ := a
      refine le_trans (unit r e) (le_trans ?_ (Finset.single_le_sum
        (f:=fun j => ind (f r e j)) (fun _ _ => ind_nn _) (Finset.mem_univ k)))
      simp [ind,hk]
    · rw [show ind (¬ ∃ k, f r e k) = 1 by simp [ind,a],mul_one]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => ind_nn _))
  have unif (r : R) : avg (fun e => ∑ k, ind (f r e k)) ≤ (t:ℝ) * v := by
    rw [avg_sum]
    have a (k : Fin t) : avg (fun e => ind (f r e k)) ≤ v := h (fun x => list x k) (common r)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => a k)
  refine le_trans (avg_mono (fun r => avg_mono (row r))) ?_
  simp_rw [avg_add]
  exact add_le_add bad ((avg_mono unif).trans_eq (avg_const _))

theorem recovery_step (T : ℕ) (t : 0 < T) (h : G.RobustSound (1/(T:ℝ)^2))
    (list : X → Fin (2*T) → L) (common : R → Y → S)
    (accept : R → E → ℝ) (unit : ∀ r e, accept r e ≤ 1)
    (bad : avg (fun r => avg (fun e => accept r e * ind
      (¬ ∃ k, G.validHit e (list (G.left e) k) (common r (G.right e))))) ≤ 1/(T:ℝ)) :
    avg (fun r => avg (accept r)) ≤ 3/(T:ℝ) := by
  refine le_trans (G.recovery h list common accept unit bad) (le_of_eq ?_)
  have z : (0:ℝ) < T := Nat.cast_pos.mpr t
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

#print axioms recovery_step
end Projection

end
end FlowShop.Game
