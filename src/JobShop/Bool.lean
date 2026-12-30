import JobShop.BoolClean
import JobShop.BoolEdge
import JobShop.BoolRotation
import JobShop.Assign

/-! Joint instantiation of (7), allocation, colouring, candidate words,
    synchronization and the agreeing-pairs bound. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
open JS.Assign
variable {V E : Type} {φ : E → Clause V} {p B m g d Δ : ℕ}
variable [Fintype E] [Fintype V] [NeZero g]

def positionsCount (Δ m d M g : ℕ) :=
  ncolors (deg Δ) m d M g + ncolors (deg Δ) m d M g

omit [NeZero g] in
theorem positionsCount_pos {M : ℕ} : 0 < positionsCount Δ m d M g := by
  unfold positionsCount ncolors
  positivity

omit [NeZero g] in
theorem positionsCount_bound {M : ℕ} (hg : g ≤ M) :
    positionsCount Δ m d M g * g ≤ digitsBound (deg Δ) m d * M :=
  digits_bound hg

theorem construction (hg : ∃ t, g = 1 + t * m.factorial)
    (ho : OccBound φ Δ) (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (hm : 2 * deg Δ * (g ^ d)^6 ≤ Fintype.card E)
    (hl : Limit (deg Δ) m d ≤ g) :
    ∃ (f : Allocation m g d φ)
      (pos : Position (Copy m) V E (positionsCount Δ m d (Fintype.card E) g)),
      BalancedCopies f Δ ∧ ConflictFree f hg ∧ Colored f pos ∧ Earlier pos ∧
      ∀ s, Fintype.card (Query f s) * g^2 ≤ queryFactor (deg Δ) m d * Fintype.card E := by
  obtain ⟨f,hbal,hf⟩ := allocateCopies hg ho hm hl
  have hd : ∀ b, (univ.filter fun r => b ∈ reads (φ := φ) r).card ≤ deg Δ := by
    intro b
    exact (bit_degree ho b).trans (by unfold deg; omega)
  obtain ⟨pos,hc,he⟩ := positions f hg (deg_pos Δ) hd cover hbal
  exact ⟨f,pos,hbal,hf,hc,he,fun s => queries f (deg_pos Δ) hbal s⟩

theorem variables_bound (cover : ∀ v : V, ∃ e i, (φ e).name i = v) :
    Fintype.card V ≤ 3 * Fintype.card E := by
  have hs : Function.Surjective
      (fun t : (e : E) × Fin (φ e).width => (φ t.1).name t.2) := by
    intro v
    obtain ⟨e,i,hi⟩ := cover v
    exact ⟨⟨e,i⟩,hi⟩
  apply (Fintype.card_le_of_surjective _ hs).trans
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : E, 3 := sum_le_sum (fun e _ => by simp [(φ e).upper])
    _ = _ := by simp [mul_comm]

theorem bits_bound (cover : ∀ v : V, ∃ e i, (φ e).name i = v) :
    Fintype.card (Bit φ) ≤ 33 * Fintype.card E := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have h := variables_bound cover
  have h' := card_rows φ
  omega

theorem brute_force_bound (cover : ∀ v : V, ∃ e i, (φ e).name i = v) :
    Fintype.card (V → F) ≤ 2^(3 * Fintype.card E) := by
  rw [Fintype.card_fun, ZMod.card]
  exact pow_le_pow_right₀ (by decide) (variables_bound cover)

def search (φ : E → Clause V) : Finset (V → F) :=
  univ.filter fun z => ∀ e, (φ e).holds z

theorem small_instance {ψ : E → Raw V} (hn : ∀ e, 0 < (ψ e).width) :
    (search (Raw.clean ψ hn)).Nonempty ↔ ∃ z, ∀ e, (ψ e).holds z := by
  rw [← Raw.preserves_sat hn]
  simp [search, Finset.Nonempty]

theorem search_size {ψ : E → Raw V} (hn : ∀ e, 0 < (ψ e).width)
    {K : ℕ} (hM : Fintype.card (Raw.Kept ψ) ≤ K) :
    Fintype.card (Raw.Active ψ → F) ≤ 2^(3*K) :=
  by
    rw [Fintype.card_fun, ZMod.card]
    exact pow_le_pow_right₀ (by decide)
      ((variables_bound (Raw.cover hn)).trans (Nat.mul_le_mul_left _ hM))

end
end JS.BoolSys

