import MatrixWorkGap
import RouteMatchingBudget
namespace SharpFlow.Tests.Ports.Numbered.Quote
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 2400


abbrev Dense := Array (Array ℕ)
abbrev Solver := Dense → ℕ × ℕ

def pack (m n : ℕ) (r : Grid) : Dense :=
  (((List.range m).map (fun i => (List.range n).map (r i))).map List.toArray).toArray

def read (a : Dense) : Grid :=
  fun i j => (a[i]?.bind fun row => row[j]?).getD 0

def Shape (m n : ℕ) (a : Dense) : Prop :=
  a.size = m ∧ ∀ i, i < m → ∃ row, a[i]? = some row ∧ row.size = n

def Same (m n : ℕ) (r s : Grid) := ∀ i j, i < m → j < n → r i j = s i j

variable {m n : ℕ} {r s : Grid}

theorem pack_shape (m n : ℕ) (r : Grid) : Shape m n (pack m n r) := by
  refine ⟨by simp [pack],?_⟩
  intro i hi
  exact ⟨((List.range n).map (r i)).toArray,
    by simp [pack,List.getElem?_eq_getElem,hi],by simp⟩

theorem cells (m n : ℕ) (r : Grid) : Same m n (read (pack m n r)) r := by
  intro i j hi hj
  simp [pack,read,List.getElem?_eq_getElem,hi,hj]

theorem Same.pack_eq (h : Same m n r s) : pack m n r = pack m n s := by
  have e : (List.range m).map (fun i => (List.range n).map (r i)) =
      (List.range m).map (fun i => (List.range n).map (s i)) := by
    apply List.map_congr_left
    intro i hi
    apply List.map_congr_left
    intro j hj
    exact h i j (List.mem_range.mp hi) (List.mem_range.mp hj)
  rw [pack,pack,e]

theorem Same.symm (h : Same m n r s) : Same m n s r :=
  fun i j hi hj => (h i j hi hj).symm

theorem Same.restricted (h : Same m n r s) (v : Eliminate.Restricted r m n) :
    Eliminate.Restricted s m n := by
  intro i hi
  obtain ⟨⟨j,⟨hj,p⟩,unique⟩,size⟩ := v i hi
  refine ⟨⟨j,⟨hj,by rwa [←h i j hi hj]⟩,?_⟩,?_⟩
  · rintro k ⟨hk,large⟩
    exact unique k ⟨hk,by rwa [h i k hi hk]⟩
  · intro k hk
    rw [←h i k hi hk]
    exact size k hk

open Finset
theorem Same.height_eq (h : Same m n r s) : height r m n = height s m n := by
  apply congrArg Finset.card
  apply Finset.image_congr
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  exact h i j (mem_range.mp hi) (mem_range.mp hj)

theorem Same.variation_eq (h : Same m n r s) :
    variation r m n = variation s m n := by
  apply Finset.sup_congr rfl
  intro j hj
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [h k j (mem_range.mp hk) (mem_range.mp hj),
    h i j (mem_range.mp hi) (mem_range.mp hj)]

theorem Same.scale (h : Same m n r s) (j : Scale) : j.eval m n r = j.eval m n s := by
  cases j <;> simp only [Scale.eval,h.height_eq,h.variation_eq]

theorem Same.feasible (h : Same m n r s) {y : ℕ → ℕ → ℝ} {C : ℝ}
    (v : RealTimes.Rectangular r y m n C) :
    RealTimes.Rectangular s y m n C := by
  refine ⟨v.nonneg,?_,?_,?_⟩
  · intro i j hi hj
    rw [←h i j hi hj]
    exact v.cap _ _ hi hj
  · intro i k j ik hk hj
    rw [←h i j (ik.trans hk) hj]
    exact v.route _ _ _ ik hk hj
  · intro i j k hi jk hk
    rw [←h i j hi (jk.trans hk),←h i k hi hk]
    exact v.mutex _ _ _ hi jk hk

/-- The algorithm sees a single chosen extension of each input array.
    Its behavior on other extensions is unrestricted. -/
def canonical (A : Algorithm) : Algorithm where
  start m n r := A.start m n (read (pack m n r))
  time m n r := A.time m n (read (pack m n r))

theorem lift {A : Algorithm} {j : Scale} {L p d : ℕ}
    (ok : Guarantees A j L p d) : Guarantees (canonical A) j L p d := by
  intro m n r hn hm size strict
  have h := cells m n r
  obtain ⟨feas,ratio⟩ := ok m n _ hn hm (size.trans_eq (h.scale j).symm)
    (h.symm.restricted strict)
  refine ⟨h.feasible feas,?_⟩
  intro y C schedule
  have z := ratio y C (h.symm.feasible schedule)
  rw [h.scale j] at z
  exact z

end SharpFlow.Tests.Ports.Numbered.Quote
#print axioms SharpFlow.Tests.Ports.Numbered.Quote.lift

