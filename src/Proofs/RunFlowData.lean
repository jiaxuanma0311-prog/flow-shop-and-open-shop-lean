import RunFlowTie

/-! Preprocessing. Names of compressed operations are the distinct
    owner values. Sort these names once per job and cache the ordered
    table for both address directions. -/
namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


def orderedKeys (s : Shop) (j : ℕ) := keySort id (keys s j).toList

theorem lookup (s : Shop) (j : ℕ) :
    (orderedKeys s j).1 = List.ofFn (fun i : Fin (keys s j).card => idx s j i.val) ∧
    (orderedKeys s j).2 ≤ s.m^2 := by
  obtain ⟨p,h,w⟩ := sorted_cost id (keys s j).toList
  rw [length_toList] at w
  have bound : (keys s j).card ≤ s.m :=
    card_image_le.trans ((card_le_card (filter_subset _ _)).trans (card_range _).le)
  let e := (keys s j).orderIsoOfFin rfl
  have ie (i : Fin (keys s j).card) : idx s j i.val = (e i).val := by
    rw [idx,dif_pos i.isLt];rfl
  let f := fun i : Fin (keys s j).card => idx s j i.val
  have inj : Function.Injective f := by
    intro x y he
    apply e.injective
    apply Subtype.ext
    exact (ie x).symm.trans (he.trans (ie y))
  refine ⟨unique (fun _ _ he => he) h ?_ (p.trans ?_),w.trans (Nat.pow_le_pow_left bound _)⟩
  · apply List.pairwise_ofFn.mpr
    intro x y lt
    exact ((idx_order x.isLt y.isLt).mpr lt).le
  · apply (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_ofFn.mpr inj)).mpr
    intro x
    rw [mem_toList,List.mem_ofFn]
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,(ie i).trans (congrArg Subtype.val hi)⟩
    · rintro ⟨i,rfl⟩
      exact idx_mem i.isLt

/-- Address work for the input. Each original entry contributes two
    load additions, minimum and maximum tests, the prior comparison and
    increment, a group division, two owner additions and an activity
    test. Two walks of the same job's table cover deduplication and
    reverse lookup. For every piece and possible machine test membership
    by owner and positivity, maintain both endpoints and compute scaled
    weights by two products, a quotient and normalization. Per-piece
    work covers the duration, minimum test, prefix duration and tie key.
    Initial scalar formulas use the remaining constant charge. -/
def dataCost (s : Shop) :=
  16 + 10*(s.n*s.m) + 2*(s.n*s.m)*s.m +
    (∑ j ∈ range s.n, (orderedKeys s j).2) +
    Fintype.card (Op s) * (8*s.m+6)

theorem data_cost (s : Shop) (hn : 0 < s.n) : dataCost s ≤ 43*(s.n*s.m)^2 := by
  let N := s.n*s.m
  have h : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have pos : 1 ≤ N := Nat.mul_pos hn s.pos
  have n : N ≤ N^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ pos
  have m : s.n*s.m^2 ≤ N^2 := by
    rw [sq,←mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ h) (le_of_eq (sq N).symm)
  have r := sum_le_sum (s:=range s.n) (fun j _ => (lookup s j).2)
  rw [sum_const,card_range,smul_eq_mul] at r
  have a : 2*N*s.m ≤ 2*N*N := Nat.mul_le_mul_left _ h
  have b : Fintype.card (Op s) * (8*s.m+6) ≤ N*(8*N+6) :=
    Nat.mul_le_mul (op_count s) (by omega)
  unfold dataCost
  change 16 + 10*N + 2*N*s.m + _ + _ ≤ 43*N^2
  nlinarith [r.trans m]


end
end FlowShop.RunFlow

