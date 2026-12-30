import CubicPush
namespace FlowShop.Cubic
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows FlowShop.RunFlow
noncomputable section
open scoped Classical
set_option maxHeartbeats 900000
variable {s : Shop} {ω M : ℝ}

variable {L : ℕ}

theorem other_machine (t : Op s → ℕ) (r : (build s).Row L) (j : (build s).Col L)
    (u : Op s) (x : Fin s.m) (h : x ≠ r.2.1) :
    delta L t (u,x) (pos r j) = 0 := by
  apply if_neg
  intro a
  exact h (congrArg (fun z : Pos s => z.1.2.1) a.2)

theorem other_job (t : Op s → ℕ) (r : (build s).Row L) (j : (build s).Col L)
    (x : Fin s.n) (i : Fin ((build s).n x)) (h : x ≠ j.1) :
    delta L t (⟨x,i⟩,r.2.1) (pos r j) = 0 := by
  apply if_neg
  intro a
  exact h (congrArg (fun z : Pos s => z.2.1) a.2)

theorem one_piece (t : Op s → ℕ) (r : (build s).Row L) (j : (build s).Col L)
    (i : Fin ((build s).n j.1)) :
    delta L t (⟨j.1,i⟩,r.2.1) (pos r j) =
      term ((build s).e j.1) L j.2.val r.1.val ((build s).c j.1)
        ((build s).extend ((build s).rows L (key t)) 0 j.1) r.2.1 r.2.2 i.val := by
  rcases r with ⟨k,x,y⟩
  simp only [delta,dest,pos,index,tag,Prod.mk.injEq,Paths.expn,
    term,Paths.extend,dif_pos i.isLt,active,coefficient,value]
  by_cases e : (build s).e j.1 i.val = k.val
  · by_cases g : (build s).c j.1 x i.val = 0
    · simp [g]
    · simp [e,k.isLt,g,and_comm]
  · simp [e]

theorem all_pieces (t : Op s → ℕ) (r : (build s).Row L) (j : (build s).Col L) :
    (sweep L t).1 (pos r j) =
      (build s).matrix L ((build s).rows L (key t)) 0 r j := by
  rw [sweep_value,Fintype.sum_prod_type]
  have collapse (u : Op s) :
      ∑ x, delta L t (u,x) (pos r j) = delta L t (u,r.2.1) (pos r j) :=
    sum_eq_single_of_mem _ (mem_univ _) (fun x _ h => other_machine t r j u x h)
  simp_rw [collapse]
  rw [Fintype.sum_sigma,sum_eq_single_of_mem j.1 (mem_univ _)]
  · rw [Paths.matrix,entry,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => one_piece t r j i
  · intro x _ h
    exact sum_eq_zero fun i _ => other_job t r j x i h

def packed (L : ℕ) (t : Op s → ℕ) (r : ↥(live L t)) (j : (build s).Col L) :=
  (sweep L t).1 (pos r.val j)

theorem matrix_eq (L : ℕ) (t : Op s → ℕ) :
    packed L t = mat L t := by
  funext r j
  exact all_pieces t r.val j

theorem dense_eq (s : Shop) (l : Round s) (t : Op s → ℕ) :
    packed (l.val+1) t = (fun r j => (cell s l t r j).1) := by
  rw [matrix_eq]
  funext r j
  exact (exact_cell s l t r j).1.symm

end
end FlowShop.Cubic

