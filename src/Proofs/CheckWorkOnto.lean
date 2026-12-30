import CheckWorkBridge

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths.Seed.Existence

theorem onto {m n a : ℕ} {Z : Type} (e : Z ≃ Fin a) (d : Description Z m n) :
    ∃ g : Fin (m*n*a+1) → Fin n,
      (g (Fin.last _),d.2.1,fun (k : Fin m) (q : Fin n) (x : Z) =>
        g (Fin.castSucc (pair (pair k q) (e x)))) = d := by
  let f (p : Fin (m*n*a)) :=
    let y : Fin (m*n) × Fin a := finProdFinEquiv.symm p
    let z : Fin m × Fin n := finProdFinEquiv.symm y.1
    d.2.2 z.1 z.2 (e.symm y.2)
  refine ⟨Fin.snoc (α:=fun _ => Fin n) f d.1,?_⟩
  apply Prod.ext
  · exact Fin.snoc_last (α:=fun _ : Fin (m*n*a+1) => Fin n) _ _
  apply Prod.ext
  · rfl
  funext k q x
  change Fin.snoc (α:=fun _ : Fin (m*n*a+1) => Fin n) f d.1
    (Fin.castSucc (pair (pair k q) (e x))) = d.2.2 k q x
  rw [Fin.snoc_castSucc]
  simp only [f,pair,Equiv.symm_apply_apply]

theorem desc_onto (i : ℕ) (d : (S i).Desc) :
    ∃ g : Dest i, desc i g d.2.1 = d :=
  onto (m:=W i) (n:=Q i) (letterIndex i) d
end SharpFlow.Advice.Eliminate.CheckWork
