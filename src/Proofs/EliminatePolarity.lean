import EliminateCertified

namespace SharpFlow.Advice.Eliminate
namespace Program

def Sub (a b : Bits) := ∀ i, atBit a i = true → atBit b i = true

theorem step_anti (x : Bits) (L : Layer) {a b : Bits} (h : Sub a b) :
    Sub (step x b L) (step x a L) := by
  have mono (p : Port) : read x a p = true → read x b p = true := by
    cases p with
    | bit i => exact h i
    | lit | key => exact id
  intro i
  simp only [atBit,step,List.getElem?_map]
  cases L[i]? with
  | none => simp
  | some g =>
    change nand (read x b g.1) (read x b g.2) = true → nand (read x a g.1) (read x a g.2) = true
    by_contra! no
    have hf : read x a g.1 = true ∧ read x a g.2 = true := by
      simpa [nand] using no.2
    have hb := no.1
    simp [nand,mono _ hf.1,mono _ hf.2] at hb

theorem polarity (p : Program) (x : Bits) :
    (∀ a b, Sub a b → run x a p = true → run x b p = true) ∨
    (∀ a b, Sub a b → run x b p = true → run x a p = true) := by
  induction p with
  | nil => exact .inl (fun _ _ h => h 0)
  | cons L p ih =>
    rcases ih with m|m
    · exact .inr (fun _ _ h => m _ _ (step_anti x L h))
    · exact .inl (fun _ _ h => m _ _ (step_anti x L h))

theorem extreme (p : Program) (x w : Bits) (h : run x w p = true) :
    ∃ b : Bool, run x (List.replicate w.length b) p = true := by
  rcases polarity p x with m|m
  · refine ⟨true,m _ _ ?_ h⟩
    intro i
    by_cases hi : i < w.length
    · simp [atBit,List.getElem?_replicate,hi]
    · simp [atBit,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  · refine ⟨false,m _ _ ?_ h⟩
    intro i
    by_cases hi : i < w.length <;> simp [atBit,List.getElem?_replicate,hi]

end Program

namespace Sampling
open scoped Classical

theorem coord {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y) (x : X) (y : Y) :
    atBit (encodeMap f) (Fintype.equivFin (X × Y) (x,y)).val = true ↔ f x = y := by
  simp only [atBit,encodeMap,List.getElem?_ofFn,dif_pos (Fin.isLt _)]
  simp

theorem Shape.illegal_extreme {i α : ℕ} (S : Shape i α) (b : Bool) :
    S.legal (List.replicate S.proofBits b) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  let f : S.Field → Shape.State i × Bool := parse (List.replicate S.proofBits b)
  have eq : encodeMap f = List.replicate S.proofBits b := beq_iff_eq.mp ok
  let x : S.Field := Sum.inl none
  have const (y : Shape.State i × Bool) : b = true ↔ f x = y := by
    have h := coord f x y
    have hi : (Fintype.equivFin (S.Field × (Shape.State i × Bool)) (x,y)).val < S.proofBits :=
      by rw [Shape.proofBits,← Fintype.card_prod]; exact Fin.isLt _
    rw [eq] at h
    simpa [atBit,List.getElem?_replicate,hi] using h
  have yes := (const _).mpr rfl
  have eq' := (const ((f x).1,!(f x).2)).mp yes
  have diff {Z : Type} (p : Z × Bool) : p ≠ (p.1,!p.2) := by
    rcases p with ⟨z,_|_⟩ <;> simp
  exact diff (f x) eq'


theorem Compilation.all_clean_good {D : Advised} {α c : ℕ} (T : Compilation D α c)
    (i : ℕ) (x : Bits) (len : x.length = D.width i) (h : (T.shape i).clean x = true) :
    (T.shape i).goodTable x := by
  suffices ok : D.valid i x from ((T.accepted _ _).mp ok).2.2
  refine ⟨len,?_⟩
  rintro ⟨w,l,ok⟩
  obtain ⟨b,hb⟩ := Program.extreme _ _ _ ok
  rw [l,T.compute _ _ _ len (by simp),T.cert] at hb
  simp [Shape.check,h,Shape.illegal_extreme] at hb

end Sampling
end SharpFlow.Advice.Eliminate
