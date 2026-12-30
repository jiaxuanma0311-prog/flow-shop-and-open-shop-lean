import CurrentCostOutput
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Output
variable {s : Shop} {k : ℕ} {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
  (d : Cuts s k I) (u : Blocks I C) (x : ℕ → I → ℤ)

/-- Only nonempty batches need a schedule or a time offset. -/
def active := univ.image (assigned u x)
def batch (z : Slot) := listed u x z.1 (z.2:ℤ) d.item
def seq (z : Slot) := (sort (batch d u x z)).1
def duration (z : Slot) :=
  (range s.m).sup (table s.m (seq d u x z)).free
def location (i : I) (a : ℕ) :=
  let z := assigned u x i
  offset (active u x) (duration d u x) z +
    (table s.m (seq d u x z)).entry a (d.item i).job
def positive (a j : ℕ) :=
  ∑ i, if (d.item i).job = j ∧ hits (d.item i) a then location d u x i a else 0
def starts := Compose.restore s.p (positive d u x)
def makespan := ∑ z ∈ active u x, duration d u x z

omit [DecidableEq C] [DecidableEq I] in
theorem positive_read {i : I} {a : ℕ} (h : hits (d.item i) a) :
    positive d u x a (d.item i).job = location d u x i a := by
  unfold positive
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact if_pos ⟨rfl,h⟩
  intro t _ ne
  exact if_neg fun g => ne (d.unique _ _ _ ((d.cover _ _).mp g.2) ((d.cover _ _).mp h) g.1)

omit [DecidableEq C] [DecidableEq I] in
theorem member (i : I) : assigned u x i ∈ active u x := mem_image_of_mem _ (mem_univ i)

omit [DecidableEq C] [DecidableEq I] in
theorem seq_has {z : Slot} {b : Interval} (h : b ∈ seq d u x z) :
    ∃ i, d.item i = b := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp ((sort_perm _).mem_iff.mp h)
  exact ⟨i,e⟩

omit [DecidableEq C] [DecidableEq I] in
theorem split_at (present : ∀ i, d.item i ∈ seq d u x (assigned u x i))
    (i : I) (a : ℕ) (h : hits (d.item i) a) :
    let z := assigned u x i
    ∃ l t, seq d u x z = l ++ d.item i::t ∧
      location d u x i a = offset (active u x) (duration d u x) z + start (clock t) (d.item i) a := by
  intro z
  have ha := (d.valid _ _ ((d.cover _ _).mp h)).1
  obtain ⟨l,b,t,e,v,w,y⟩ := lookup ha (l:=seq d u x z)
    (j:=(d.item i).job) ⟨d.item i,present i,rfl,h⟩
  have hb : b ∈ seq d u x z := by rw [e]; simp
  obtain ⟨p,rfl⟩ := seq_has d u x hb
  have eq := d.unique _ _ _ ((d.cover _ _).mp w) ((d.cover _ _).mp h) v
  subst p
  exact ⟨l,t,e,congrArg (offset (active u x) (duration d u x) z + ·) y⟩

theorem lookup_line (m : ℕ) (r : Interval) (l : List Interval)
    (mem : r ∈ l)
    (sep : ∀ v ∈ l, ∀ a, v.job = r.job → hits r a → hits v a → v = r) :
    ∃ b t, l = b ++ r::t ∧ ∀ a < m, hits r a →
      (table m l).entry a r.job = start (clock t) r a := by
  induction l with
  | nil => simp at mem
  | cons v l ih =>
    by_cases same : v = r
    · subst v
      refine ⟨[],l,rfl,?_⟩
      intro a ha e
      simp only [table,e,and_self,if_true]
      exact (line_ok _ _ (table_ok _ _).2).2 _ ha
    · obtain ⟨b,t,eq,h⟩ := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))
        (fun u hu => sep u (by simp [hu]))
      refine ⟨v::b,t,congrArg (List.cons v) eq,?_⟩
      intro a ha hit
      have no : ¬ (v.job = r.job ∧ hits v a) :=
        fun p => same (sep v (by simp) a p.1 hit p.2)
      simp only [table,if_neg no,h a ha hit]

omit [DecidableEq C] [DecidableEq I] in
theorem assemble_table (present : ∀ i, d.item i ∈ seq d u x (assigned u x i))
    (route : Follows d.item (assigned u x)) :
    Compose.Schedule s.p (starts d u x) s.m s.n (makespan d u x) := by
  let sl := assigned u x
  let prev := offset (active u x) (duration d u x)
  have low (i a) : prev (sl i) ≤ location d u x i a := Nat.le_add_right _ _
  have cost (i a) (hi : hits (d.item i) a) :
      location d u x i a + (d.item i).p ≤ prev (sl i) + duration d u x (sl i) := by
    obtain ⟨l,t,e,b⟩ := split_at d u x present i a hi
    rw [b,Nat.add_assoc]
    apply Nat.add_le_add_left
    have small := (d.valid _ _ ((d.cover _ _).mp hi)).1
    have hm := clock_mono l (d.item i::t) a
    rw [clock,if_pos hi,←e] at hm
    have z := le_sup (f:=(table s.m (seq d u x (sl i))).free) (mem_range.mpr small)
    rw [(table_ok _ _).2 a small] at z
    exact hm.trans z
  have next (i t a b) (h : hits (d.item i) a) (fwd : precedes (sl i) (sl t)) :
      location d u x i a + (d.item i).p ≤ location d u x t b :=
    (cost i a h).trans ((offset_step _ (member u x i) fwd).trans (low t b))
  apply Compose.restore_zero
  constructor
  · intro a j ha hj hp
    obtain ⟨i,job,hit,len⟩ := d.reprs a j ha hj hp
    rw [←len,←job,positive_read d u x hit]
    exact (cost i a hit).trans (offset_bound _ (member u x i))
  · intro a b j ab hb hj hp hq
    obtain ⟨i,job,hit,len⟩ := d.reprs a j (by omega) hj hp
    obtain ⟨t,job',hit',_⟩ := d.reprs b j hb hj hq
    have v := positive_read d u x hit
    have v' := positive_read d u x hit'
    rw [job] at v
    rw [job'] at v'
    rw [v,v',←len]
    by_cases same : i = t
    · subst t
      obtain ⟨_,t,_,both⟩ := lookup_line s.m (d.item i) _ (present i) (by
        intro r hu m jobs hi hu'
        obtain ⟨p,rfl⟩ := seq_has d u x hu
        rw [d.unique p i m ((d.cover _ _).mp hu') ((d.cover _ _).mp hi) jobs])
      simp only [location]
      rw [both a (by omega) hit,both b hb hit',Nat.add_assoc]
      exact Nat.add_le_add_left (later_machine _ _ hit ab) _
    · exact next i t _ _ hit (route i t same (job.trans job'.symm) a b hit hit' ab)
  · intro a j z ha hjz hz hp hq
    obtain ⟨i,job,hit,len⟩ := d.reprs a j ha (by omega) hp
    obtain ⟨t,job',hit',len'⟩ := d.reprs a z ha hz hq
    have v := positive_read d u x hit
    have v' := positive_read d u x hit'
    rw [job] at v
    rw [job'] at v'
    rw [v,v',←len,←len']
    rcases slot_cases (sl i) (sl t) with fwd|same|bwd
    · exact Or.inl (next i t a a hit fwd)
    · obtain ⟨l,w,e,b₁⟩ := split_at d u x present i a hit
      obtain ⟨l',w',e',b₂⟩ := split_at d u x present t a hit'
      change assigned u x i = assigned u x t at same
      rw [same] at e
      have q := same_machine (by omega : (d.item i).job ≠ (d.item t).job)
        hit hit' (e.symm.trans e')
      rw [b₁,b₂,same]
      omega
    · exact Or.inr (next t i a a hit' bwd)

end Output
end
end CurrentUpper.Charged

