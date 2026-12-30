import T1.Restore

namespace FinalT1
open Finset

/-! Step 4. Only represented batches and machines are visited.
    The ordering of nominal powers of two is the ordering of their exponents. -/

namespace Queue
variable {α : Type} [DecidableEq α] (xs : Finset α) (time : α → ℕ)
    (before : α → α → Prop) [DecidableRel before]

def elapsed (i : α) := ∑ k ∈ xs.filter (fun k => before k i), time k

theorem bound {i : α} (hi : i ∈ xs) (irr : ¬before i i) (ys : Finset α) (mem : i ∈ ys)
    (sub : ∀ k ∈ xs, before k i → k ∈ ys) :
    elapsed xs time before i + time i ≤ ∑ k ∈ ys, time k := by
  rw [elapsed,add_comm,←sum_insert (show i ∉ xs.filter (fun k => before k i) by simp [irr])]
  apply sum_le_sum_of_subset
  intro k hk
  rcases mem_insert.mp hk with rfl|h
  · exact mem
  · exact sub k (mem_filter.mp h).1 (mem_filter.mp h).2

theorem finish {i : α} (hi : i ∈ xs) (irr : ¬before i i) :
    elapsed xs time before i + time i ≤ ∑ k ∈ xs, time k :=
  bound xs time before hi irr xs hi (fun _ h _ => h)

theorem step {i k : α} (hi : i ∈ xs) (irr : ¬before i i)
    (ord : before i k) (sub : ∀ t, before t i → before t k) :
    elapsed xs time before i + time i ≤ elapsed xs time before k :=
  bound xs time before hi irr _ (mem_filter.mpr ⟨hi,ord⟩)
    (fun t ht h => mem_filter.mpr ⟨ht,sub t h⟩)

end Queue

namespace Shop
variable (s : Shop) (e z : s.Op → ℕ)

def active : Finset ℕ := univ.image (fun i : s.Op => s.mac i.val)
def key (i : s.Op) : ℕ × ℕ := (z i,e i)
def slots : Finset (ℕ × ℕ) := univ.image (s.key e z)
def lane (t : ℕ × ℕ) (a : ℕ) : Finset s.Op :=
  (s.machines a).filter fun i => z i = t.1 ∧ e i = t.2
def duration (t : ℕ × ℕ) :=
  s.active.sup (fun a => ∑ i ∈ s.lane e z t a, s.p i.val)
def earlier (u t : ℕ × ℕ) := u.1 < t.1 ∨ u.1 = t.1 ∧ u.2 < t.2
instance : DecidableRel earlier := fun _ _ => by unfold earlier; infer_instance
def offset := Queue.elapsed (s.slots e z) (s.duration e z) earlier
def span := ∑ t ∈ s.slots e z, s.duration e z t
def work (i : s.Op) :=
  Queue.elapsed (s.lane e z (s.key e z i) (s.mac i.val)) (fun k => s.p k.val)
    (fun t u => s.job t.val < s.job u.val) i
def raw (i : s.Op) := s.offset e z (s.key e z i) + s.work e z i
def partialStart (i : Fin s.N) := if h : 0 < s.p i then s.raw e z ⟨i,h⟩ else 0
def start := Visits.restore s.job s.p true (s.partialStart e z)

theorem active_le : s.active.card ≤ s.N := card_image_le.trans (card_univ.trans_le s.ops_le)
theorem slots_le : (s.slots e z).card ≤ s.N := card_image_le.trans (card_univ.trans_le s.ops_le)
theorem key_mem (i : s.Op) : s.key e z i ∈ s.slots e z := mem_image_of_mem _ (mem_univ _)
theorem mem_lane (i : s.Op) : i ∈ s.lane e z (s.key e z i) (s.mac i.val) := by
  simp [lane,machines,key]

theorem duration_le (t : ℕ × ℕ) : s.duration e z t ≤ s.B := by
  unfold duration
  apply Finset.sup_le_iff.mpr
  intro a _
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans (s.mac_le a)

theorem span_le : s.span e z ≤ s.N * s.B := by
  calc
    _ ≤ ∑ _ ∈ s.slots e z, s.B := sum_le_sum (fun t _ => s.duration_le e z t)
    _ = (s.slots e z).card * s.B := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (s.slots_le e z)

theorem work_le (i : s.Op) : s.work e z i + s.p i.val ≤ s.duration e z (s.key e z i) := by
  refine le_trans (b := ∑ k ∈ s.lane e z (s.key e z i) (s.mac i.val), s.p k.val) ?_ ?_
  · exact Queue.finish _ (fun k => s.p k.val) (fun t u => s.job t.val < s.job u.val)
      (s.mem_lane e z i) (lt_irrefl _)
  · exact le_sup (f := fun a => ∑ k ∈ s.lane e z (s.key e z i) a, s.p k.val)
      (mem_image_of_mem (fun i : s.Op => s.mac i.val) (mem_univ i))

theorem within (i : s.Op) :
    s.raw e z i + s.p i.val ≤ s.offset e z (s.key e z i) + s.duration e z (s.key e z i) := by
  rw [raw,add_assoc]
  exact Nat.add_le_add_left (s.work_le e z i) _

theorem deadline (i : s.Op) : s.raw e z i + s.p i.val ≤ s.span e z :=
  (s.within e z i).trans (Queue.finish _ _ earlier (s.key_mem e z i) (by simp [earlier]))

theorem across (i k : s.Op) (ord : earlier (s.key e z i) (s.key e z k)) :
    s.raw e z i + s.p i.val ≤ s.raw e z k := by
  refine (s.within e z i).trans (le_trans (b := s.offset e z (s.key e z k)) ?_
    (Nat.le_add_right _ _))
  exact Queue.step _ _ earlier (s.key_mem e z i) (by simp [earlier]) ord
    (by intro u h; unfold earlier at *; omega)

theorem in_lane (i k : s.Op) (eq : s.key e z i = s.key e z k)
    (mac : s.mac i.val = s.mac k.val) (job : s.job i.val < s.job k.val) :
    s.raw e z i + s.p i.val ≤ s.raw e z k := by
  rw [raw,raw,eq,add_assoc]
  apply Nat.add_le_add_left
  rw [work,work,eq,mac]
  have h := s.mem_lane e z i
  rw [eq,mac] at h
  exact Queue.step (i:=i) (k:=k) _ (fun i => s.p i.val) (fun t u => s.job t.val < s.job u.val)
    h (lt_irrefl _) job (fun _ a => lt_trans a job)

theorem disjoint_machine (i k : s.Op) (ne : i.val ≠ k.val) (mac : s.mac i.val = s.mac k.val) :
    s.raw e z i + s.p i.val ≤ s.raw e z k ∨ s.raw e z k + s.p k.val ≤ s.raw e z i := by
  by_cases eq : s.key e z i = s.key e z k
  · rcases lt_or_gt_of_ne (show s.job i.val ≠ s.job k.val from fun h => ne (s.uniq _ _ h mac)) with h|h
    · exact .inl (s.in_lane e z i k eq mac h)
    · exact .inr (s.in_lane e z k i eq.symm mac.symm h)
  · have comp : earlier (s.key e z i) (s.key e z k) ∨ earlier (s.key e z k) (s.key e z i) := by
      simp only [earlier,key,Prod.mk.injEq] at *
      omega
    exact comp.imp (s.across e z i k) (s.across e z k i)

theorem integral (route : ∀ i k : s.Op, i.val < k.val → s.job i.val = s.job k.val → z i < z k) :
    s.Feasible (fun i => (s.start e z i : ℝ)) (s.span e z) := by
  have job (i k : s.Op) (lt : i.val < k.val) (eq : s.job i.val = s.job k.val) :
      s.raw e z i + s.p i.val ≤ s.raw e z k :=
    s.across e z i k (.inl (route i k lt eq))
  unfold Feasible start
  rw [Visits.restore_cast]
  apply Visits.restore_valid
  refine ⟨Nat.cast_nonneg _,?_,?_,?_⟩
  · intro i hi
    refine ⟨Nat.cast_nonneg _,?_⟩
    rw [partialStart,dif_pos hi]
    exact_mod_cast s.deadline e z ⟨i,hi⟩
  · intro _ i k pi pk lt eq
    rw [partialStart,partialStart,dif_pos pi,dif_pos pk]
    exact_mod_cast job ⟨i,pi⟩ ⟨k,pk⟩ lt eq
  · intro i k _ _ ne pi pk share
    rw [partialStart,partialStart,dif_pos pi,dif_pos pk]
    rcases share with hj|hm
    · rcases lt_or_gt_of_ne ne with h|h
      · left; exact_mod_cast job ⟨i,pi⟩ ⟨k,pk⟩ h hj
      · right; exact_mod_cast job ⟨k,pk⟩ ⟨i,pi⟩ h hj.symm
    · exact_mod_cast s.disjoint_machine e z ⟨i,pi⟩ ⟨k,pk⟩ ne hm

end Shop
end FinalT1

