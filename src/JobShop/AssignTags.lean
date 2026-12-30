import JobShop.Assign
import JobShop.AsymptTags
import JobShop.BoolGap

/-! One choice of all the lists, ordered digits and code permutations for
the actual recurrence system and actual comparison strings. -/
namespace JS.Assign
open Finset JS.BoolSys JS.Asympt
open scoped Classical
noncomputable section

variable {V E : Type} {φ : E → Clause V} {Δ m g d : ℕ}
variable [Fintype E] [Fintype V] [NeZero g] {A : ℝ}

def cutoff (m d Δ : ℕ) (A : ℝ) :=
  threshold m d (deg Δ) (Limit (deg Δ) m d) (queryFactor (deg Δ) m d) A

theorem actual_codes (f : Allocation m g d φ) (hd : 0 < d)
    (bal : BalancedCopies f Δ) (h : g^(12*d) ≤ Fintype.card E)
    (hA : 1 ≤ A)
    (hl : 2*(tagBase m (queryFactor (deg Δ) m d) : ℝ)*A*Real.exp 1^2 < (g:ℝ)) :
    ∃ code : Tag m g (Query f) → Code.OrderOf (nextPower ⌈A*g⌉₊ * depth (Fintype.card E) g),
      ∀ x y, x ≠ y → Code.Apart (depth (Fintype.card E) g) (code x) (code y) := by
  exact code_family (Query f) m hd h (fun s => queries f (deg_pos Δ) bal s) hA hl

set_option maxHeartbeats 800000 in
theorem setup (hd : 0 < d) (hE : 0 < Fintype.card E)
    (ho : OccBound φ Δ) (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (hA : 1 ≤ A) (large : cutoff m d Δ A ≤ Fintype.card E)
    (gridEq : g = gridSize m d (Fintype.card E))
    (hg : ∃ t, g = 1 + t * m.factorial) :
    let M := Fintype.card E
    let p := ncolors (deg Δ) m d M g
    let q := nextPower ⌈A*g⌉₊ * depth M g
    (p+p)*g ≤ digitsBound (deg Δ) m d * M ∧
    (q:ℝ) ≤ 4*A*((M:ℝ)/g) ∧
    ∃ (f : Allocation m g d φ) (pos : Position (Copy m) V E (p+p))
      (code : Tag m g (Query f) → Code.OrderOf q),
      BalancedCopies f Δ ∧ ConflictFree f hg ∧ Colored f pos ∧ Earlier pos ∧
      (∀ s, Fintype.card (Query f s) * g^2 ≤ queryFactor (deg Δ) m d * M) ∧
      (∀ x y, x ≠ y → Code.Apart (depth M g) (code x) (code y)) := by
  have params := parameters hd hE hA large
  dsimp only at params
  rw [← gridEq] at params
  obtain ⟨_,_,hl,hm,hpow,hgap,hq⟩ := params
  obtain ⟨f,hb,hf⟩ := allocateCopies hg ho hm hl
  have hdeg : ∀ b, (univ.filter fun r => b ∈ reads (φ := φ) r).card ≤ deg Δ := by
    intro b
    exact (bit_degree ho b).trans (by unfold deg; omega)
  obtain ⟨pos,hc,he⟩ := positions f hg (deg_pos Δ) hdeg cover hb
  obtain ⟨code,hcode⟩ := actual_codes f hd hb hpow hA hgap
  have hgm := (Nat.le_self_pow (by omega : 12*d ≠ 0) g).trans hpow
  exact ⟨digits_bound hgm,hq,f,pos,code,hb,hf,hc,he,
    fun s => queries f (deg_pos Δ) hb s,hcode⟩

end
end JS.Assign
