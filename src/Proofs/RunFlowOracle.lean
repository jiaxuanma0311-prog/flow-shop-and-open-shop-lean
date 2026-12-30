import RunFlowTie

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


/-- The external vector balancing subroutine includes its time charge.
    An empty matrix is allowed. -/
structure Oracle (ω M : ℝ) where
  solve : ∀ (I J : Type) [Fintype I] [Fintype J], (I → J → ℚ) → (J → Bool) × ℕ
  signs : ∀ (I J : Type) [Fintype I] [Fintype J] (a : I → J → ℚ),
    (∀ j, ∑ i, (a i j)^2 ≤ 1) →
    ∀ i, |∑ j, Paths.bit ((solve I J a).1 j) * a i j| ≤ 99
  cost : ∀ (I J : Type) [Fintype I] [Fintype J] (a : I → J → ℚ),
    (∀ j, ∑ i, (a i j)^2 ≤ 1) → 1 ≤ Fintype.card J →
    ((solve I J a).2:ℝ) ≤ M * ((Fintype.card I:ℝ) * Fintype.card J +
      (Fintype.card J:ℝ)^(ω+2) * Real.log (2*(Fintype.card J:ℝ))^3)

variable {ω M : ℝ}

def live (L : ℕ) (t : Op s → ℕ) : Finset ((build s).Row L) :=
  univ.filter (fun r => ∃ o : Op s,
    (build s).expn o = r.1.val ∧ (build s).rows L (key t) r.2.1 o = r.2.2)

theorem live_small (L : ℕ) (t : Op s → ℕ) :
    (live L t).card ≤ (s.n*s.m)*s.m := by
  let witness (r : ↥(live L t)) := (mem_filter.mp r.property).2.choose
  let id (r : ↥(live L t)) := (witness r,r.val.2.1)
  have inj : Function.Injective id := by
    rintro ⟨⟨k,x,a⟩,hr⟩ ⟨⟨l,y,b⟩,hu⟩ eq
    let r : ↥(live L t) := ⟨(k,x,a),hr⟩
    let u : ↥(live L t) := ⟨(l,y,b),hu⟩
    have i : (build s).expn (witness r) = k.val ∧
        (build s).rows L (key t) x (witness r) = a := (mem_filter.mp hr).2.choose_spec
    have j : (build s).expn (witness u) = l.val ∧
        (build s).rows L (key t) y (witness u) = b := (mem_filter.mp hu).2.choose_spec
    have ex : x = y := congrArg Prod.snd eq
    have eo : witness r = witness u := congrArg Prod.fst eq
    have ek := Fin.ext (i.1.symm.trans ((congrArg (build s).expn eo).trans j.1))
    have eb : a = b := by rw [←i.2,←j.2,eo,ex]
    exact Subtype.ext (Prod.ext ek (Prod.ext ex eb))
  have h := Fintype.card_le_of_injective id inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (op_count s))

def mat (L : ℕ) (t : Op s → ℕ) (r : ↥(live L t)) (j : (build s).Col L) :=
  (build s).matrix L ((build s).rows L (key t)) 0 r.val j

def call (o : Oracle ω M) (L : ℕ) (t : Op s → ℕ) :=
  o.solve _ _ (mat L t)

theorem norm (L : ℕ) (t : Op s → ℕ) (j : (build s).Col L) :
    ∑ r, mat L t r j ^ 2 ≤ 1 := by
  let a := (build s).matrix L ((build s).rows L (key t)) 0
  change (∑ r : ↥(live L t), (a r.val j)^2) ≤ 1
  rw [← sum_subtype (live L t) (fun _ => Iff.rfl) (fun r => (a r j)^2)]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    ((build s).matrix_norm (valid s) L _ _ j)

theorem signed (o : Oracle ω M) (L : ℕ) (t : Op s → ℕ) :
    (build s).OneRound L (key t) (call o L t).1 := by
  apply (build s).one_round
  intro r
  by_cases active : r ∈ live L t
  · exact o.signs _ _ (mat L t) (norm L t) ⟨r,active⟩
  · have zero (j : (build s).Col L) :
        (build s).matrix L ((build s).rows L (key t)) 0 r j = 0 := by
      by_contra ne
      have u : r ∈ (build s).used L (key t) := mem_filter.mpr ⟨mem_univ _,j,ne⟩
      obtain ⟨z,_,e,g⟩ := (build s).witness u
      exact active (mem_filter.mpr ⟨mem_univ _,z,e,g⟩)
    simp [zero]

end
end FlowShop.RunFlow

