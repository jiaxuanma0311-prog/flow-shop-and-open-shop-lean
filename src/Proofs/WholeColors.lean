import BlockEnd
import SegmentTransfer
import Compose

/-! Interval coloring with explicit operation identities. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {s : Shop} {I : Type} [DecidableEq I]

def usage (b : Finset I) (v : I → Part s) (f : I → ℕ) (i c : ℕ) :=
  ∑ o ∈ b, if f o = c then atMachine (v o) i else 0

omit [DecidableEq I] in
theorem lighter (b : Finset I) (v : I → Part s) (f : I → ℕ) (i w : ℕ)
    (h : ∑ o ∈ b, atMachine (v o) i ≤ w) :
    ∃ c < A s, usage b v f i c ≤ w / A s := by
  have hA := (bounds s).2.2.1
  have t : ∑ c ∈ range (A s), usage b v f i c ≤ w := by
    unfold usage
    rw [sum_comm]
    apply le_trans _ h
    apply sum_le_sum
    intro o _
    simp only [sum_ite_eq]
    split <;> simp
  by_contra! bad
  have lower := sum_le_sum (s:=range (A s))
      (f:=fun _ => w / A s + 1) (g:=usage b v f i)
      (fun c hc => bad c (mem_range.mp hc))
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm] at lower
  have y := (Nat.le_div_iff_mul_le hA).mpr (lower.trans t)
  omega

theorem colored (v : I → Part s) (w : ℕ) (b : Finset I)
    (sh : ∀ o ∈ b, (v o).Short)
    (cap : ∀ i, ∑ o ∈ b, atMachine (v o) i ≤ w) :
    ∃ f : I → ℕ, (∀ o ∈ b, f o < A s) ∧
      ∀ i c, usage b v f i c ≤ w / A s + L s := by
  induction b using Finset.strongInductionOn with
  | _ b ih =>
    rcases b.eq_empty_or_nonempty with rfl|nb
    · exact ⟨fun _ => 0,by simp,by simp [usage]⟩
    obtain ⟨o,ho,mx⟩ := exists_max_image b (fun x => (v x).first) nb
    let a := b.erase o
    have sub : a ⊆ b := erase_subset _ _
    have low (i) : ∑ y ∈ a, atMachine (v y) i ≤ w :=
      le_trans (sum_le_sum_of_subset sub) (cap i)
    obtain ⟨f,hf,hc⟩ := ih a (erase_ssubset ho) (fun x hx => sh x (sub hx)) low
    obtain ⟨c,lt,sm⟩ := lighter a v f (v o).first w (low _)
    let g (x : I) := if x = o then c else f x
    refine ⟨g,?_,?_⟩
    · intro y hy
      unfold g
      split
      · exact lt
      · exact hf _ (mem_erase.mpr ⟨by assumption,hy⟩)
    intro i d
    have eq : usage b v g i d =
        (if c = d then atMachine (v o) i else 0) + usage a v f i d := by
      unfold usage
      conv => lhs; rw [← insert_erase ho, sum_insert (not_mem_erase _ _)]
      congr 1
      · simp [g]
      · apply sum_congr rfl
        intro y hy
        simp [g,(mem_erase.mp hy).1]
    rw [eq]
    by_cases hit : c = d ∧ i ∈ (v o).machines
    · obtain ⟨rfl,hi⟩ := hit
      have pull : usage a v f i c ≤ usage a v f (v o).first c := by
        apply sum_le_sum
        intro y hy
        by_cases use : f y = c ∧ i ∈ (v y).machines
        · obtain ⟨he,hm⟩ := use
          have ht := (v y).interval.mpr
            ⟨mx y (sub hy),((v o).interval.mp hi).1.trans ((v y).interval.mp hm).2⟩
          simp only [he,ite_true,atMachine,if_pos hm,if_pos ht,← (v y).time hm,
            ← (v y).time ht,le_refl]
        · unfold atMachine
          split_ifs <;> simp_all only [not_and,le_refl,Nat.zero_le] <;> tauto
      have len : (v o).duration ≤ L s := ((v o).fits (sh o ho)).2.2
      rw [if_pos rfl,atMachine,if_pos hi,← (v o).time hi,add_comm]
      exact Nat.add_le_add (pull.trans sm) len
    · have z : (if c = d then atMachine (v o) i else 0) = 0 := by
        unfold atMachine
        split_ifs <;> tauto
      rw [z,zero_add]
      exact hc i d

end
end FlowShop.Whole

