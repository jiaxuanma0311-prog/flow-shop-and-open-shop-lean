import GapGameBounded

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical Polynomial
noncomputable section

namespace Interpolation

variable {K A : Type} [Field K] {d : ℕ}

def poly (a : Fin (d+1) → K) : Polynomial K :=
  ∑ i, C (a i) * X ^ i.val

theorem small (a : Fin (d+1) → K) : (poly a).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

theorem coeff_at (a : Fin (d+1) → K) (i : Fin (d+1)) : (poly a).coeff i.val = a i := by
  rw [poly,finset_sum_coeff]
  simp only [coeff_C_mul_X_pow,Fin.val_inj]
  simp

variable [Fintype K]

/-- Evaluation at d+1 distinct points is a permutation of the coefficient
    vectors. This gives the interpolation code without a polynomial oracle. -/
theorem onto (pts : Fin (d+1) → K) (distinct : Function.Injective pts) :
    Function.Surjective (fun a : Fin (d+1) → K => fun i => (poly a).eval (pts i)) := by
  apply Finite.surjective_of_injective
  intro a b h
  have eq : poly a = poly b := by
    by_contra ne
    have sub : Finset.univ.image pts ⊆ (poly a - poly b).roots.toFinset := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots (sub_ne_zero.mpr ne), IsRoot, Polynomial.eval_sub]
      exact sub_eq_zero.mpr (congrFun h i)
    have bnd := (Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((natDegree_sub_le _ _).trans (max_le (small a) (small b)))))
    rw [Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_fin] at bnd
    exact Nat.not_succ_le_self d bnd
  funext i
  exact (coeff_at a i).symm.trans ((congrArg (fun p : Polynomial K => p.coeff i.val) eq).trans
    (coeff_at b i))

structure Codebook (A K : Type) [Field K] (d : ℕ) where
  code : A → Polynomial K
  digits : A ↪ (Fin (d+1) → K)
  inj : Function.Injective code
  short : ∀ a, (code a).natDegree ≤ d
  systematic : ∀ a (i : Fin (d+1)), (code a).eval (i.val : K) = digits a i

variable {q : ℕ} [Fact q.Prime]

def build (emb : A ↪ (Fin (d+1) → ZMod q)) (length : d < q) : Codebook A (ZMod q) d := by
  let pts (i : Fin (d+1)) := (i.val : ZMod q)
  have ne : Function.Injective pts := by
    intro i j e
    have hi := lt_of_lt_of_le i.isLt length
    have hj := lt_of_lt_of_le j.isLt length
    have h := congrArg ZMod.val e
    rw [show pts i = (i.val : ZMod q) by rfl,show pts j = (j.val : ZMod q) by rfl,
      ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at h
    exact Fin.ext h
  let a (s : A) := (onto pts ne (emb s)).choose
  have eq (s : A) (i : Fin (d+1)) : (poly (a s)).eval (pts i) = emb s i :=
    congrFun (onto pts ne (emb s)).choose_spec i
  refine ⟨fun s => poly (a s),emb,?_,fun _ => small _,eq⟩
  intro s t h
  apply emb.injective
  funext i
  rw [←eq,←eq]
  exact congrArg (fun p : Polynomial (ZMod q) => p.eval (pts i)) h

def book [Fintype A] (length : d < q) (size : Fintype.card A ≤ q^(d+1)) :
    Codebook A (ZMod q) d :=
  build (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]; exact size)).some length

#print axioms book
end Interpolation

end
end FlowShop.Game.Projection
