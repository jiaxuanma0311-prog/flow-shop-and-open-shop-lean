import JointAppendix
import Mathlib.Data.Finset.Sort
namespace FlowShop.CurrentPaths.Joint.Family
open Finset
noncomputable section
/-- Sorting an arbitrary extension of the first L distinct positions
works. If the raw list is longer, the extension is forced. -/
theorem sorted_path {J L : ℕ} (l : List ℕ) (len : L ≤ J)
    (inc : List.Sorted (· < ·) l) (bounded : ∀ i ∈ l, i < J) :
    ∃ f : Fin L → ℕ, StrictMono f ∧ (∀ i, f i < J) ∧ (l.take L).Sublist (List.ofFn f) := by
  have h : (l.take L).toFinset ⊆ range J := fun i hi =>
    mem_range.mpr (bounded i ((List.take_sublist _ _).subset (List.mem_toFinset.mp hi)))
  have small : (l.take L).toFinset.card ≤ L :=
    (List.toFinset_card_le _).trans (by simp)
  obtain ⟨s,sub,dom,hs⟩ := exists_subsuperset_card_eq h small (by simpa)
  let f := s.orderEmbOfFin hs
  refine ⟨f,f.strictMono,fun i => mem_range.mp (dom (s.orderEmbOfFin_mem hs _)),?_⟩
  have all : l.take L ⊆ List.ofFn f := by
    intro i hi
    apply List.mem_ofFn.mpr
    change i ∈ Set.range f
    rw [show Set.range f = ↑s from range_orderEmbOfFin _ hs]
    exact sub (List.mem_toFinset.mpr hi)
  have h₁ : List.Sorted (· < ·) (l.take L) := inc.sublist (List.take_sublist _ _)
  have h₂ : List.Sorted (· < ·) (List.ofFn f) := List.pairwise_ofFn.mpr f.strictMono
  exact List.sublist_of_subperm_of_sorted (h₁.nodup.subperm all) h₁ h₂

theorem adjust {J L : ℕ} {Ω : Type} (raw : Ω → List ℕ) (len : L ≤ J)
    (inc : ∀ w, List.Sorted (· < ·) (raw w)) (bounded : ∀ w i, i ∈ raw w → i < J) :
    ∃ path : Ω → Fin L → ℕ, (∀ w, StrictMono (path w)) ∧
      (∀ w i, path w i < J) ∧
      ∀ w, (raw w).length ≤ L → (raw w).Sublist (List.ofFn (path w)) := by
  choose path ok using fun w => sorted_path (raw w) len (inc w) (bounded w)
  refine ⟨path,fun w => (ok w).1,fun w => (ok w).2.1,fun w h => ?_⟩
  simpa [List.take_of_length_le h] using (ok w).2.2
end
end FlowShop.CurrentPaths.Joint.Family

