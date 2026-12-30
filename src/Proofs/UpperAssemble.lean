import UpperSlots
import Compose

namespace CurrentUpper
open Finset FlowShop
noncomputable section
variable {I : Type}

/-- Each original positive entry is present in its own job's interval. -/
def Represents (p : ℕ → ℕ → ℕ) (m n : ℕ) (v : I → Interval) :=
  ∀ a j, a < m → j < n → 0 < p a j →
    ∃ i, (v i).job = j ∧ hits (v i) a ∧ (v i).p = p a j

def Follows (v : I → Interval) (slot : I → Slot) :=
  ∀ i t, i ≠ t → (v i).job = (v t).job → ∀ a b, hits (v i) a → hits (v t) b →
    a < b → precedes (slot i) (slot t)

def Costs (list : Slot → List Interval) (time : Slot → ℕ) :=
  ∀ z, ∀ x y r, list z = x ++ r::y → ∀ a, hits r a →
    start (clock y) r a + r.p ≤ time z

theorem assemble {p : ℕ → ℕ → ℕ} {m n : ℕ} {v : I → Interval}
    (reprs : Represents p m n v)
    {slots : Finset Slot} {time : Slot → ℕ} {slot : I → Slot}
    (member : ∀ i, slot i ∈ slots) (route : Follows v slot)
    {list : Slot → List Interval} (present : ∀ i, v i ∈ list (slot i))
    (cap : Costs list time) : ∃ starts, Compose.Schedule p starts m n (∑ b ∈ slots, time b) := by
  have cut : ∀ i, ∃ x y, list (slot i) = x ++ v i :: y :=
    fun i => List.append_of_mem (present i)
  choose before tail eq using cut
  let localTime := fun i a => start (clock (tail i)) (v i) a
  let atTime := fun i a => offset slots time (slot i) + localTime i a
  have cost (i a) (h : hits (v i) a) :
      atTime i a + (v i).p ≤ offset slots time (slot i) + time (slot i) := by
    unfold atTime localTime
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (cap _ _ _ _ (eq i) a h) _
  have next (i t a b) (h : hits (v i) a) (fwd : precedes (slot i) (slot t)) :
      atTime i a + (v i).p ≤ atTime t b :=
    (cost i a h).trans ((offset_step time (member i) fwd).trans (Nat.le_add_right _ _))
  let valid := fun a j => a < m ∧ j < n ∧ 0 < p a j
  have owner : ∀ a j, valid a j → ∃ i, (v i).job = j ∧ hits (v i) a ∧ (v i).p = p a j :=
    fun a j h => reprs a j h.1 h.2.1 h.2.2
  let starts := fun a j => if h : valid a j then atTime (owner a j h).choose a else 0
  have link (a j : ℕ) (ha : a < m) (hj : j < n) (hp : 0 < p a j) :
      ∃ i, (v i).job = j ∧ hits (v i) a ∧ (v i).p = p a j ∧ starts a j = atTime i a := by
    have h : valid a j := ⟨ha,hj,hp⟩
    obtain ⟨job,hit,len⟩ := (owner a j h).choose_spec
    exact ⟨_,job,hit,len,by simp [starts,h]⟩
  refine ⟨Compose.restore p starts, Compose.restore_zero ?_⟩
  constructor
  · intro a j ha hj hp
    obtain ⟨i,_,hit,len,st⟩ := link a j ha hj hp
    rw [st,←len]
    exact (cost i a hit).trans (offset_bound time (member i))
  · intro a b j hab hb hj hp hq
    obtain ⟨i,job,hit,len,st⟩ := link a j (by omega) hj hp
    obtain ⟨t,job',hit',_,st'⟩ := link b j hb hj hq
    rw [st,st',←len]
    by_cases same : i = t
    · subst t
      unfold atTime localTime
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (later_machine _ _ hit hab) _
    · exact next i t a b hit (route i t same (job.trans job'.symm) a b hit hit' hab)
  · intro a j l ha hjl hl hp hq
    obtain ⟨i,job,hit,len,st⟩ := link a j ha (by omega) hp
    obtain ⟨t,job',hit',len',st'⟩ := link a l ha hl hq
    rw [st,st',←len,←len']
    rcases slot_cases (slot i) (slot t) with fwd|same|bwd
    · exact Or.inl (next i t a a hit fwd)
    · have lists := (eq i).symm.trans ((congrArg list same).trans (eq t))
      have local_pair := same_machine (by omega : (v i).job ≠ (v t).job) hit hit' lists
      unfold atTime localTime
      rw [same]
      omega
    · exact Or.inr (next t i a a hit' bwd)

end
end CurrentUpper
