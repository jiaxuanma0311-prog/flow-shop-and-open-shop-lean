import T1.Schedule
import T1.CostSearch

/-! Sparse implementation of Step 4. The finite index type s.Op indexes the
    positive-visit array compacted in preprocessing, retaining original indices.
    Values of tabulate are stored tables. A subsequent read costs one access.
    The fold operations include the loop test, increment, accumulator read,
    binary update and write. The extra unit covers initialization. -/
namespace FinalT1.Output
open Finset

structure Run (α : Type) where
  val : α
  cost : ℕ

namespace Run
variable {α β : Type}
def rd (x : α) : Run α := ⟨x,1⟩
def pair (f : α → α → β) (a b : Run α) : Run β :=
  ⟨f a.val b.val, a.cost + b.cost + 1⟩
def gate (h : Run Bool) (x : Run ℕ) : Run ℕ :=
  ⟨if h.val then x.val else 0,h.cost + x.cost + 1⟩
def both := pair (fun a b : Bool => a && b)
def either := pair (fun a b : Bool => a || b)
def eq := pair (fun a b : ℕ => decide (a = b))
def lt := pair (fun a b : ℕ => decide (a < b))
def add := pair (fun a b : ℕ => a+b)
variable [Fintype α]
def tabulate (f : α → Run β) : Run (α → β) :=
  ⟨fun i => (f i).val,1+∑ i, ((f i).cost+3)⟩
def sumTable (f : α → Run ℕ) : Run ℕ :=
  ⟨∑ i, (f i).val,1+∑ i, ((f i).cost+5)⟩
def maxTable (f : α → Run ℕ) : Run ℕ :=
  ⟨univ.sup (fun i => (f i).val),1+∑ i, ((f i).cost+5)⟩
def testAll (f : α → Run Bool) : Run Bool :=
  ⟨decide (∀ i, (f i).val = true),1+∑ i, ((f i).cost+5)⟩
end Run

open Run
variable (s : Shop) (e z : s.Op → ℕ)

def same (k i : s.Op) :=
  both (Run.eq (rd (z k)) (rd (z i))) (Run.eq (rd (e k)) (rd (e i)))
def machine (k i : s.Op) :=
  Run.eq (rd (s.mac k.val)) (rd (s.mac i.val))
def before (k i : s.Op) :=
  either (Run.lt (rd (z k)) (rd (z i)))
    (both (Run.eq (rd (z k)) (rd (z i))) (Run.lt (rd (e k)) (rd (e i))))

/-- One flag per positive operation. At equal keys keep the earliest
    occurrence in the input array. The array indices are loop registers. -/
def heads := tabulate fun i : s.Op => testAll fun k : s.Op =>
  either (pair (fun a b : Bool => a != b) (same s e z k i) (⟨true,0⟩ : Run Bool))
    (⟨decide (i ≤ k),1⟩ : Run Bool)

/-- The machine of each listed positive operation is checked, with
    duplicate machines harmless for max. Durations are cached by index. -/
def lengths := tabulate fun i : s.Op => maxTable fun a : s.Op =>
  sumTable fun k : s.Op => gate (both (machine s k a) (same s e z k i)) (rd (s.p k.val))

def offsets (h : s.Op → Bool) (d : s.Op → ℕ) :=
  tabulate fun i : s.Op => sumTable fun k : s.Op =>
    gate (both (rd (h k)) (before s e z k i)) (rd (d k))
def total (h : s.Op → Bool) (d : s.Op → ℕ) :=
  sumTable fun k : s.Op => gate (rd (h k)) (rd (d k))

def begins (o : s.Op → ℕ) := tabulate fun i : s.Op =>
  Run.add (rd (o i)) (sumTable fun k : s.Op =>
    gate (both (both (machine s k i) (same s e z k i))
      (Run.lt (rd (s.job k.val)) (rd (s.job i.val)))) (rd (s.p k.val)))

/-- The positive start array may use original IDs as direct addresses.
    For deleted operations take the maximum completion among preceding
    positive visits, the completion of the last such visit on a valid route. -/
def last (b : s.Op → ℕ) (i : Fin s.N) := maxTable fun k : s.Op =>
  gate (both (⟨decide (k.val < i),1⟩ : Run Bool)
    (Run.eq (rd (s.job k.val)) (rd (s.job i))))
    (Run.add (rd (b k)) (rd (s.p k.val)))
def restore (b : s.Op → ℕ) := tabulate fun i : Fin s.N =>
  let v := last s b i
  (⟨if hp : 0 < s.p i then b ⟨i,hp⟩ else v.val, v.cost+3⟩ : Run ℕ)

def execute : Run ((Fin s.N → ℕ) × ℕ) :=
  let h := heads s e z
  let d := lengths s e z
  let o := offsets s e z h.val d.val
  let u := total s h.val d.val
  let b := begins s e z o.val
  let a := restore s b.val
  ⟨(a.val,u.val), h.cost + d.cost + (o.cost + u.cost) + b.cost + a.cost⟩

theorem same_iff (k i : s.Op) :
    (same s e z k i).val = true ↔ s.key e z k = s.key e z i := by
  simp [same,Shop.key,both,Run.eq,pair,rd]

theorem head_iff (i : s.Op) :
    (heads s e z).val i = true ↔ i ∈ Cost.reps univ (s.key e z) := by
  simp only [heads,tabulate,testAll,decide_eq_true_eq,Cost.reps,mem_filter,mem_univ,true_and,
    forall_const,either,pair,Bool.or_eq_true]
  simp [← same_iff,imp_iff_not_or]

theorem length_eq (i : s.Op) :
    (lengths s e z).val i = s.duration e z (s.key e z i) := by
  have eq (a : s.Op) :
      (∑ k : s.Op, (gate (both (machine s k a) (same s e z k i)) (rd (s.p k.val))).val) =
      ∑ k ∈ s.lane e z (s.key e z i) (s.mac a.val), s.p k.val := by
    simp only [Shop.lane,Shop.machines,Shop.key,filter_filter,sum_filter]
    simp [gate,both,machine,same,Run.eq,pair,rd]
  simp only [lengths,tabulate,maxTable,sumTable,eq,Shop.duration,Shop.active,sup_image,Function.comp_def]

theorem sum_once (f : ℕ × ℕ → ℕ) :
    (∑ k : s.Op, if (heads s e z).val k then f (s.key e z k) else 0) =
    ∑ t ∈ s.slots e z, f t := by
  obtain ⟨cover,inj⟩ := Cost.compact univ (s.key e z)
  rw [← sum_filter,Shop.slots,←cover,sum_image inj]
  congr 1
  ext i
  simp [head_iff]

theorem total_eq :
    (total s (heads s e z).val (lengths s e z).val).val = s.span e z := by
  simp only [total,sumTable,gate,rd,length_eq]
  exact sum_once s e z (s.duration e z)

theorem offset_eq (i : s.Op) :
    (offsets s e z (heads s e z).val (lengths s e z).val).val i = s.offset e z (s.key e z i) := by
  rw [Shop.offset,Queue.elapsed,sum_filter,←sum_once]
  simp only [offsets,tabulate,sumTable,gate,both,rd,pair,Bool.and_eq_true,length_eq]
  apply sum_congr rfl
  intro k _
  by_cases h : (heads s e z).val k = true <;>
    simp [h,before,Run.lt,Run.eq,pair,rd,either,both,Shop.earlier,Shop.key]

theorem begins_eq :
    (begins s e z (offsets s e z (heads s e z).val (lengths s e z).val).val).val = s.raw e z := by
  funext i
  simp only [begins,tabulate,Run.add,pair,rd,sumTable,offset_eq,Shop.raw,Shop.work,Queue.elapsed,
    Shop.lane,Shop.machines,filter_filter,sum_filter]
  simp [gate,both,machine,same,Run.eq,Run.lt,pair,rd,Shop.key,and_assoc]

theorem restore_eq
    (route : ∀ i k : s.Op, i.val < k.val → s.job i.val = s.job k.val → z i < z k) :
    (restore s (s.raw e z)).val = s.start e z := by
  funext i
  simp only [restore,tabulate,Shop.start,Visits.restore]
  by_cases pi : 0 < s.p i
  · simp [pi,Shop.partialStart]
  simp only [dif_neg pi,if_neg pi,if_true,last,maxTable,gate,both,Run.eq,Run.add,pair,rd,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : (Visits.prior s.job s.p i).Nonempty
  · rw [dif_pos h]
    let j := (Visits.prior s.job s.p i).max' h
    have hj : j ∈ Visits.prior s.job s.p i := max'_mem _ _
    obtain ⟨lt,eq,pos⟩ := (mem_filter.mp hj).2
    change _ = s.partialStart e z j + s.p j
    rw [Shop.partialStart,dif_pos pos]
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      split
      next hk =>
        have mem : k.val ∈ Visits.prior s.job s.p i :=
          mem_filter.mpr ⟨mem_univ _,hk.1,hk.2,k.property⟩
        rcases (le_max' _ _ mem).eq_or_lt with same|before
        · have same' : k = (⟨j,pos⟩ : s.Op) := Subtype.ext same
          rw [same']
        · exact (s.across e z k ⟨j,pos⟩ (.inl (route k ⟨j,pos⟩ before (hk.2.trans eq.symm)))).trans
            (Nat.le_add_right _ _)
      next => exact Nat.zero_le _
    · refine le_trans ?_ (le_sup (b:= (⟨j,pos⟩ : s.Op)) (mem_univ _))
      simp [lt,eq]
  · rw [dif_neg h]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro k _
    exact le_of_eq (if_neg fun hk =>
      h ⟨k.val,mem_filter.mpr ⟨mem_univ _,hk.1,hk.2,k.property⟩⟩)

theorem execute_eq
    (route : ∀ i k : s.Op, i.val < k.val → s.job i.val = s.job k.val → z i < z k) :
    (execute s e z).val = (s.start e z,s.span e z) := by
  simp only [execute,begins_eq,total_eq,restore_eq s e z route]

end FinalT1.Output
