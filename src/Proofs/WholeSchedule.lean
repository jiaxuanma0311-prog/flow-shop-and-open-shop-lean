import WholeAcross
import WholeIndex

/-! Substitution of the per-operation times in the original integer
matrix, including restoration of zero visits. -/
namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


open FlowShop.Compose
variable {s : Shop} {t : Op s → ℕ}

def put (c : Colors t) (i j : ℕ) :=
  if h : i < s.m ∧ j < s.n ∧ 0 < s.p i j then
    actual c i (address h.1 h.2.1 h.2.2) else 0

theorem put_eq (c : Colors t) {i j : ℕ} (hi : i < s.m) (hj : j < s.n)
    (hp : 0 < s.p i j) :
    put c i j = actual c i (address hi hj hp) := by
  rw [put,dif_pos (And.intro hi (And.intro hj hp))]

set_option maxHeartbeats 480000 in
theorem schedule (h : (build s).Certificate t) (c : Colors t) :
    Schedule s.p (restore s.p (put c)) s.m s.n (∑ q ∈ frames t, cost s q) := by
  apply restore_zero
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj hp
    rw [put_eq c hi hj hp,← time_eq hi hj hp]
    exact deadline h c (covers hi hj hp)
  · intro i k j lt hk hj hp hq
    have hi := lt.trans hk
    rw [put_eq c hi hj hp,put_eq c hk hj hq,← time_eq hi hj hp]
    rcases index_order hi hk hj hp hq lt with eq|l
    · have u : k ∈ (v (address hi hj hp)).machines := by
        rw [eq]
        exact covers hk hj hq
      rw [← eq]
      exact inside h c (covers hi hj hp) u lt
    · exact precedes h c (covers hi hj hp)
        (date_order (o:=address hi hj hp) (u:=address hk hj hq)
          (t:=t) (h.route ⟨j,hj⟩ _ _ l))
  · intro i j l hi lt hl hp hq
    have hj := lt.trans hl
    rw [put_eq c hi hj hp,put_eq c hi hl hq,← time_eq hi hj hp,← time_eq hi hl hq]
    exact across h c (covers hi hj hp) (covers hi hl hq) lt.ne

theorem finite_total (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, f i = FlowShop.Balance.total f n := by
  induction n with
  | zero => simp [FlowShop.Balance.total]
  | succ n ih => rw [sum_range_succ,ih,FlowShop.Balance.total]

theorem lower {a b} (h : Schedule s.p a s.m s.n b) : B s ≤ b := by
  apply max_le
  · apply Finset.sup_le
    intro j hj
    rw [finite_total]
    exact (load_lower h).2 j (mem_range.mp hj)
  · apply Finset.sup_le
    intro i hi
    rw [finite_total]
    exact (load_lower h).1 i (mem_range.mp hi)

def heights (s : Shop) := (range s.n).biUnion
  (fun j => (range s.m).image (fun i => s.p i j))

theorem times_le (s : Shop) : (times s).card ≤ (heights s).card := by
  apply card_le_card
  intro x hx
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ (mem_filter.mp hi).1⟩

def factor (s : Shop) := min (heights s).card (1+exponent (K s) 1) * (120*coeffBound)

theorem makespan (h : (build s).Certificate t) :
    ∑ q ∈ frames t, cost s q ≤ factor s * B s := by
  have le : K s ≤ 2^exponent (K s) 1 := by
    simpa using (rounded (x:=K s) (u:=1) (by decide))
  rw [factor,mul_assoc]
  exact (all_cost h le).trans (Nat.mul_le_mul_right _
    (min_le_min (times_le s) le_rfl))

def goodColors (h : (build s).Certificate t) : Colors t :=
  ⟨fun q => (choose_colors h q).choose,fun q => (choose_colors h q).choose_spec.1,
    fun q => (choose_colors h q).choose_spec.2⟩

theorem integral_schedule (s : Shop) (li : Signing) :
    ∃ a b, Schedule s.p a s.m s.n b ∧ b ≤ factor s * B s ∧
      ∀ a' b', Schedule s.p a' s.m s.n b' → b ≤ factor s * b' := by
  obtain ⟨_,h,_⟩ := sparse_batches s li
  exact ⟨_,_,schedule h (goodColors h),makespan h,
    fun _ _ other => (makespan h).trans (Nat.mul_le_mul_left _ (lower other))⟩


end
end FlowShop.Whole

