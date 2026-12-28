import SeedExistMoment

namespace FlowShop.CurrentPaths.Seed
open Real Finset Classical
noncomputable section
namespace Existence

variable {A Q R : Type} [Fintype A] [Nonempty A] {W width : ℕ}

def extend (row : Fin W → A) (i : ℕ) := if h : i < W then row ⟨i,h⟩ else Classical.arbitrary A

theorem mean_equiv {B C : Type} [Fintype B] [Fintype C] (e : B ≃ C) (f : C → ℝ) :
    mean f = mean (fun b => f (e b)) := by
  rw [mean,mean,e.sum_comp f,Fintype.card_congr e]

omit [Fintype A] [Nonempty A] in
theorem row_ext (p : Program A Q) (r s : ℕ → A) (n : ℕ)
    (same : ∀ i < n, r i = s i) (x : Q) : onRow p r n x = onRow p s n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [onRow,onRow,same n (by omega)]
    exact ih (fun i a => same i (by omega)) _

theorem uniform_row (p : Program A Q) (n : ℕ) (x : Q) :
    mean (fun r : Fin n → A => onRow p (extend r) n x) = fresh p n x := by
  induction n generalizing x with
  | zero =>
    simp only [onRow,fresh,mean_const]
  | succ n ih =>
    let e : (A × (Fin n → A)) ≃ (Fin (n+1) → A) := Fin.snocEquiv (fun _ => A)
    rw [mean_equiv e,mean_product,fresh]
    apply congrArg mean
    funext a
    rw [← ih]
    apply congrArg mean
    funext r
    have tail : extend (e (a,r)) n = a := by
      rw [extend,dif_pos (by omega)]
      exact Fin.snoc_last (α:=fun _ : Fin (n+1) => A) a r
    rw [onRow,tail]
    apply row_ext
    intro i h
    rw [extend,extend,dif_pos h,dif_pos (by omega)]
    exact Fin.snoc_castSucc (α:=fun _ : Fin (n+1) => A) a r ⟨i,h⟩

omit [Fintype A] [Nonempty A] in
theorem row_bounds (p : Program A Q) (row : ℕ → A) (n : ℕ) (x : Q) :
    0 ≤ onRow p row n x ∧ onRow p row n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [onRow]; split <;> norm_num
  | succ n ih => rw [onRow]; exact ih _

/-- A description consists of the starting state, accepting set and the
    W transition layers. It contains no infinite function space. -/
abbrev Description (A : Type) (W width : ℕ) :=
  Fin width × (Fin width → Bool) × (Fin W → Fin width → A → Fin width)

def machine (d : Description A W width) : Program A (Fin width) where
  step i q a := if h : i < W then d.2.2 ⟨i,h⟩ q a else q
  accept := d.2.1

theorem descriptions (A : Type) [Fintype A] (W width : ℕ) :
    Fintype.card (Description A W width) = width * (2^width *
      width^(Fintype.card A * width * W)) := by
  simp only [Description,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,pow_mul]

omit [Fintype A] [Nonempty A] in
theorem represent [Fintype Q] (h : Fintype.card Q ≤ width) (p : Program A Q) (x : Q) (W : ℕ) :
    ∃ d : Description A W width, ∀ row, onRow (machine d) row W d.1 = onRow p row W x := by
  let e : Q ↪ Fin width :=
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h)).some
  letI : Nonempty Q := ⟨x⟩
  let back := Function.invFun e
  have inv : ∀ z, back (e z) = z := Function.leftInverse_invFun e.injective
  let d : Description A W width := (e x, fun z => p.accept (back z),
    fun i q a => e (p.step i.val (back q) a))
  refine ⟨d,fun row => ?_⟩
  have run (n : ℕ) (hn : n ≤ W) (q : Q) :
      onRow (machine d) row n (e q) = onRow p row n q := by
    induction n generalizing q with
    | zero => simp only [onRow,machine,d,inv]
    | succ n ih =>
      have s : (machine d).step n (e q) (row n) = e (p.step n q (row n)) := by
        simp only [machine,d,dif_pos (show n < W from hn),inv]
      rw [onRow,onRow,s]
      exact ih (by omega) _
  exact run W le_rfl x

variable [Fintype R] [Nonempty R]

theorem exists_good {δ : ℝ} (hd : 0 < δ)
    (count : (Fintype.card (Description A W width) : ℝ) ≤ exp (Fintype.card R * δ^2 / 4)) :
    ∃ table : R → ℕ → A, good table W width δ := by
  let f (d : Description A W width) (r : Fin W → A) :=
    onRow (machine d) (extend r) W d.1
  obtain ⟨sample,all⟩ := simultaneous (R:=R) f (fun d r => (row_bounds _ _ _ _).1)
    (fun d r => (row_bounds _ _ _ _).2) hd count
  refine ⟨fun i => extend (sample i),?_⟩
  intro Q _ h p x
  obtain ⟨d,eq⟩ := represent h p x W
  have b := all d
  simp only [f,eq,uniform_row] at b
  exact b

#print axioms exists_good

end Existence
end
end FlowShop.CurrentPaths.Seed
