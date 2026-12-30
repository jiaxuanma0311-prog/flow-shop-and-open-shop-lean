import GapGameLink

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable {R A Z Dg : Type} [Field K]
variable (D : G.Decoder R J A Z)
    (step : ∀ y, D.compose.Incoming y → Dg → D.compose.Incoming y)
    (code : A → Polynomial K)

theorem fromPort_inj
    (port : ∀ y r, Function.Injective (fun e => step y e r)) (r : Dg) :
    Function.Injective (fun e => D.compose.fromPort step e r) := by
  intro e f h
  have same : D.compose.right e = D.compose.right f :=
    (step _ (D.compose.home e) r).property.symm.trans
      ((congrArg D.compose.right h).trans (step _ (D.compose.home f) r).property)
  have move {y y' : Z} (z : D.compose.Incoming y) (z' : D.compose.Incoming y')
      (eq : y = y') (out : (step _ z r).val = (step _ z' r).val) : z.val = z'.val := by
    subst y'
    exact congrArg Subtype.val (port _ _ (Subtype.ext out))
  exact move (D.compose.home e) (D.compose.home f) same h

variable [Fintype E] [Fintype R] [Fintype J] [Fintype K] [Fintype Dg] [Nonempty Dg]

/-- The new right degree is exactly the port count. -/
theorem new_right_degree (y : (J × E × R) × K) :
    Fintype.card ((D.compose.reduced step code).Incoming y) = Fintype.card Dg := by
  apply Fintype.card_congr
  exact {
    toFun := fun z => z.val.1
    invFun := fun r => ⟨(r,y.2,y.1),rfl⟩
    left_inv := by
      rintro ⟨⟨r,k,e⟩,h⟩
      change (e,k) = y at h
      subst y
      rfl
    right_inv := fun _ => rfl }

/-- Even a list of repeated queries or parallel input edges has this bound.
    The old decoder seed is fixed by the new left endpoint. -/
theorem new_left_degree
    (port : ∀ y r, Function.Injective (fun e => step y e r)) (x : R × Y) :
    Fintype.card {u // (D.compose.reduced step code).left u = x} ≤
      Fintype.card Dg * (Fintype.card K * (Fintype.card J * Fintype.card (G.Incoming x.2))) := by
  let src (u : Dg × K × J × E × R) := D.compose.fromPort step u.2.2 u.1
  let U := {u // (D.compose.reduced step code).left u = x}
  let f (u : U) : Dg × K × J × G.Incoming x.2 :=
    (u.val.1, u.val.2.1, (src u.val).1, ⟨(src u.val).2.1,congrArg Prod.snd u.property⟩)
  have inj : Function.Injective f := by
    rintro ⟨⟨r,k,e⟩,hu⟩ ⟨⟨r',k',e'⟩,hv⟩ eq
    obtain ⟨rfl,hk⟩ := Prod.mk.inj eq
    obtain ⟨rfl,hj⟩ := Prod.mk.inj hk
    obtain ⟨hq,hh⟩ := Prod.mk.inj hj
    have he := congrArg Subtype.val hh
    have hs := congrArg Prod.fst (hu.trans hv.symm)
    have hsrc : D.compose.fromPort step e r = D.compose.fromPort step e' r := by
      exact Prod.ext hq (Prod.ext he hs)
    have ee := G.fromPort_inj D step port r hsrc
    subst e'
    rfl
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f inj

omit [Nonempty Dg] [Field K] in
theorem edge_count :
    Fintype.card (Dg × K × J × E × R) =
      Fintype.card E * (Fintype.card R * Fintype.card J * Fintype.card K * Fintype.card Dg) := by
  simp only [Fintype.card_prod]
  ring

def LocalSizes (u b : ℕ) : Prop :=
    (∀ x, Fintype.card {e // G.left e = x} ≤ u^(32*b)) ∧
    (∀ y, Fintype.card (G.Incoming y) ≤ u^24)

theorem card_irrel {U : Type} {i j : Fintype U} : @Fintype.card U i = @Fintype.card U j := by
  rw [Subsingleton.elim i j]

/-- Propagate degree bounds using only the query count, port count and
    field size of the supplied local constructions. -/
theorem next_sizes {u b : ℕ} (old : G.LocalSizes (u^8) b)
    (port : ∀ y r, Function.Injective (fun e => step y e r))
    (hu : 1 ≤ u) (hb : 10 ≤ b)
    (queries : Fintype.card J ≤ (u^8)^b)
    (degree : Fintype.card Dg ≤ u^24)
    (factor : Fintype.card Dg * Fintype.card K ≤ u^25) :
    (D.compose.reduced step code).LocalSizes u b := by
  constructor
  · intro x
    refine le_trans (le_trans card_irrel.le (G.new_left_degree D step code port x)) ?_
    rw [← Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul factor (Nat.mul_le_mul queries (old.2 x.2))) ?_
    rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right hu (by omega)
  · intro y
    exact (card_irrel.trans (G.new_right_degree D step code y)).le.trans degree

theorem LocalSizes.ports {u b : ℕ} (h : G.LocalSizes u b) (hu : 1 ≤ u) (hb : 1 ≤ b) :
    Nonempty (G.Ports (u^(32*b))) := by
  apply G.ports_exist h.1
  exact fun y => (h.2 y).trans (Nat.pow_le_pow_right hu (by omega))

#print axioms new_left_degree
#print axioms next_sizes

end
end FlowShop.Game.Projection
