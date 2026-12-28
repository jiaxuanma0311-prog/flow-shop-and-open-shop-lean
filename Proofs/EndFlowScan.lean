import WholeOps

/-! Counted list insertion and scanning. Comparisons of precomputed
    numeric keys are charged once. Each scan caches its new subtotal,
    compares it with the threshold and increments the group if needed. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Windows
variable {I : Type}

def addKey (key : I → ℕ) (x : I) : List I → List I × ℕ
  | [] => ([x],0)
  | y :: ys =>
    if key x ≤ key y then (x :: y :: ys,1) else
    let a := addKey key x ys
    (y :: a.1,a.2+1)

def keySort (key : I → ℕ) : List I → List I × ℕ
  | [] => ([],0)
  | x :: xs =>
    let b := keySort key xs
    let a := addKey key x b.1
    (a.1,b.2+a.2)

def Increasing (key : I → ℕ) (xs : List I) := xs.Pairwise (fun x y => key x ≤ key y)

theorem inserted (key : I → ℕ) (x : I) (xs : List I) (h : Increasing key xs) :
    (addKey key x xs).1.Perm (x::xs) ∧
    Increasing key (addKey key x xs).1 ∧ (addKey key x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [addKey,Increasing]
  | cons y ys ih =>
    have tail := List.pairwise_cons.mp h
    rw [addKey]
    split
    · rename_i lt
      refine ⟨List.Perm.refl _,List.pairwise_cons.mpr ⟨?_,h⟩,by simp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact lt
      · exact lt.trans (tail.1 z m)
    · rename_i gt
      obtain ⟨perm,sorted,le⟩ := ih tail.2
      refine ⟨(perm.cons _).trans (List.Perm.swap _ _ _),
        List.pairwise_cons.mpr ⟨?_,sorted⟩,Nat.succ_le_succ le⟩
      intro z hz
      rcases List.mem_cons.mp (perm.mem_iff.mp hz) with rfl|m
      · exact le_of_not_ge gt
      · exact tail.1 z m

theorem sorted_cost (key : I → ℕ) (xs : List I) :
    (keySort key xs).1.Perm xs ∧
    Increasing key (keySort key xs).1 ∧ (keySort key xs).2 ≤ xs.length^2 := by
  induction xs with
  | nil => simp [keySort,Increasing]
  | cons x xs ih =>
    obtain ⟨perm,h,t⟩ := ih
    obtain ⟨u,v,w⟩ := inserted key x _ h
    rw [perm.length_eq] at w
    rw [keySort,List.length_cons]
    exact ⟨u.trans (perm.cons _),v,by dsimp; nlinarith⟩

def counted (v : ℕ → ℕ) (T : ℕ) : ℕ → (ℕ × ℕ) × ℕ
  | 0 => ((0,0),0)
  | n+1 =>
    let a := counted v T n
    let u := a.1.2 + v n
    if T ≤ u then ((a.1.1+1,0),a.2+3) else ((a.1.1,u),a.2+2)

theorem scan_cost (v : ℕ → ℕ) (T n : ℕ) :
    (counted v T n).1 = Greedy.scan v T n ∧ (counted v T n).2 ≤ 3*n := by
  induction n with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    rw [counted,Greedy.scan]
    rw [ih.1]
    split <;> exact ⟨rfl,by dsimp; omega⟩

noncomputable section
variable [Fintype I]
theorem label_cost (w s : I → ℕ) (T : ℕ) (o : I) :
    (counted (Greedy.vector w s) T ((Greedy.enumeration s).symm o).val).1.1 =
      Greedy.label w s T o ∧
    (counted (Greedy.vector w s) T (Fintype.card I)).2 ≤ 3 * Fintype.card I :=
  ⟨congrArg Prod.fst (scan_cost _ _ _).1,(scan_cost _ _ _).2⟩

end
end FlowShop.Whole
