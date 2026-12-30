import OuterDelay
import WindowSequences
namespace SharpFlow
open FlowShop FlowShop.Walk Finset
open scoped Classical
noncomputable section

variable {B Y : Type} [Fintype B] [Nonempty B] [Fintype Y] [Nonempty Y]
def allowed (H : Finset (B × Y)) (b : B) : Finset Y := univ.filter (fun y => (b,y) ∉ H)

/-- At least three quarters of the base letters have at most a quarter
    of their completions traversable. The product space counts seeds
    with multiplicity. -/
theorem product_misses (H : Finset (B × Y)) (G : Finset B)
    (many : 3/4 ≤ freq G) (few : ∀ b ∈ G, freq (allowed H b) ≤ 1/4) :
    1/4 ≤ freq H := by
  let bad := fun b => ({b} : Finset B) ×ˢ (univ \ allowed H b)
  have sub : G.biUnion bad ⊆ H := by
    rintro ⟨x,y⟩ h
    obtain ⟨b,_,z⟩ := mem_biUnion.mp h
    simpa [bad,allowed] using (show (x,y) ∈ bad x by
      have eq : x = b := mem_singleton.mp (mem_product.mp z).1
      subst x; exact z)
  have dis : (↑G : Set B).PairwiseDisjoint bad := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun x p q => ne ((mem_singleton.mp (mem_product.mp p).1).symm.trans
      (mem_singleton.mp (mem_product.mp q).1)))
  have per (b : B) (hb : b ∈ G) : (3/4:ℝ)*Fintype.card Y ≤ ((bad b).card:ℝ) := by
    have le := freq_diff univ (allowed H b)
    have f : freq (X := Y) univ = 1 := by
      simp [freq,show (Fintype.card Y : ℝ) ≠ 0 by positivity]
    rw [f] at le
    have z : 3/4 ≤ freq (univ \ allowed H b) := by linarith [few b hb]
    simp only [bad,card_product,card_singleton,one_mul]
    exact (le_div_iff₀ (by positivity : 0 < (Fintype.card Y:ℝ))).mp z
  have g := (le_div_iff₀ (by positivity : 0 < (Fintype.card B:ℝ))).mp many
  have tot := card_le_card sub
  rw [card_biUnion dis] at tot
  unfold freq
  rw [Fintype.card_prod,Nat.cast_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (3/4*Fintype.card B)*(3/4*Fintype.card Y : ℝ) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card B))
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card Y))]
    _ ≤ (G.card:ℝ)*(3/4*Fintype.card Y) := mul_le_mul_of_nonneg_right g (by positivity)
    _ = ∑ _b ∈ G, (3/4:ℝ)*Fintype.card Y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ b ∈ G, ((bad b).card:ℝ) := sum_le_sum per
    _ ≤ _ := by exact_mod_cast tot

variable {X Z U : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] [Fintype U]
variable {m n t C p d : ℕ}
open Routes
abbrev Paths (X Z : Type) (t : ℕ) := X × (Fin t → Z)

/-- Soundness from the inner targets. The remaining quantitative
    hypotheses are about the distribution of single letters, not the
    fraction of walks, existence of a delayed job, or the makespan. -/
theorem from_targets (r : Routes m n (t+1)) (s : Grid) (run : Compose.Schedule r.matrix s m n C)
    (big : 512 ≤ t+1)
    (inner : X → Z → X) (outer : (B × Paths X Z t) → U → (B × Paths X Z t))
    (ih : Mixing (transition inner) (1/32)) (oh : Mixing (transition outer) (1/32))
    (b : Lines r outer) (G : ℕ → Finset B) (many : ∀ i, i < t+1 → 3/4 ≤ freq (G i))
    (A : ℕ → B → (Fin (t+1) → Fin ((t+1)/256)) → ℕ → X → Bool)
    (small : ∀ i, i < t+1 → ∀ v ∈ G i, ∀ f ∈ Inner.choices (t+1) ((t+1)/256),
      ∑ j ∈ range (t+1), density (A i v f j) ≤ (9/10:ℝ)*(t+1))
    (witness : ∀ i, i < t+1 → ∀ v ∈ G i,
      ∀ u ∈ allowed (b.misses s (p*((t+1)/256)^2*volume m n (t+1)) (4*d) i) v,
      ∃ f, Monotone f ∧ allHits inner (A i v f) t u = true) :
    p * (t+1)^3 * volume m n (t+1) < (4*d*512^2)*C := by
  apply b.threshold run oh big
  intro i hi
  apply product_misses _ (G i) (many i hi)
  intro v hv
  exact Inner.traversal (by omega) (by omega) inner ih (A i v) (small i hi v hv)
    _ (witness i hi v hv)
end
end SharpFlow
