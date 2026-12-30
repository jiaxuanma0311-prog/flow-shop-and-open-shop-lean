import Coefficient

/-! Transfer a batch certificate on the compressed operations to
    the per-machine work bounds and the interval-coloring algorithm. -/
namespace FlowShop.Compression
open Finset FlowShop.Batching
noncomputable section

variable {s : Shop} {C p e : ℕ}

def atMachine (o : Part s) (i : ℕ) :=
  if i ∈ o.machines then s.p i o.job else 0

def load (xs : List (Part s)) (i : ℕ) := (xs.map (fun o => atMachine o i)).sum
def sumCoeff (xs : List (Part s)) (i : ℕ) :=
  (xs.map (fun o => coeff s o.job o.key i)).sum

theorem contribution (o : Part s) (i : ℕ) :
    (atMachine o i:ℚ)*s.m = coeff s o.job o.key i * (o.nominal * (A s * B s)) := by
  have a := (bounds s).2.2.1
  have b := o.posB
  have n := o.posN
  unfold atMachine coeff Part.machines
  rw [nominal_eq o]
  split
  · exact (div_mul_cancel₀ _ (by positivity)).symm
  · simp

theorem load_eq (xs : List (Part s)) (i : ℕ) (same : ∀ o ∈ xs, o.nominal = p) :
    (load xs i:ℚ)*s.m = sumCoeff xs i * (p * (A s * B s)) := by
  induction xs with
  | nil => simp [load,sumCoeff]
  | cons o xs ih =>
    have h := contribution o i
    rw [same o (by simp)] at h
    have t := ih (fun z hz => same z (by simp [hz]))
    simp only [load,sumCoeff,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at t ⊢
    rw [h,t]

def Good (C p : ℕ) (xs : List (Part s)) :=
  (∀ o ∈ xs, o.nominal = p) ∧ ∀ i, sumCoeff xs i ≤ (C:ℚ)

theorem load_bound {xs : List (Part s)} (good : Good C p xs) (i : ℕ) :
    load xs i * s.m ≤ p * (C * (A s * B s)) := by
  have t := mul_le_mul_of_nonneg_right (good.2 i)
    (show 0 ≤ (p:ℚ)*(A s*B s) by positivity)
  rw [← load_eq xs i good.1, mul_left_comm] at t
  exact_mod_cast t

def peak (xs : List (Part s)) := (range s.m).sup (load xs)

theorem peak_bound {xs : List (Part s)} (good : Good C p xs) :
    peak xs * s.m ≤ p * (C * (A s * B s)) := by
  apply (Nat.le_div_iff_mul_le s.pos).mp
  apply Finset.sup_le
  intro i _
  exact (Nat.le_div_iff_mul_le s.pos).mpr (load_bound good i)

theorem work_eq (xs : List (Part s)) (x base : ℕ) (h : ∀ o ∈ xs, o.base = base) :
    work (xs.map Part.segment) x = load xs (base+x) := by
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    have e := o.weight_eq x
    rw [h o (by simp)] at e
    rw [List.map_cons,work,e,ih (fun z hz => h z (by simp [hz]))]
    simp only [load,List.map_cons,List.sum_cons,atMachine]

def shortList (xs : List (Part s)) := (xs.map Part.segment).mergeSort reversedLE
def W (s : Shop) (C : ℕ) := C*(A s*B s)/s.m
def L (s : Shop) := B s/s.m

def ShortGroup (C : ℕ) (xs : List (Part s)) :=
  (∀ o ∈ xs, o.Short) ∧ (∃ b, ∀ o ∈ xs, o.base = b) ∧
  ∀ i, sumCoeff xs i ≤ (C:ℚ)

theorem group_bound {xs : List (Part s)} (cert : ShortGroup C xs) :
    GroupBound (A s) (W s C) (L s) (shortList xs) := by
  obtain ⟨sh,⟨b,hb⟩,cost⟩ := cert
  have g : Good C 1 xs := ⟨fun o h => o.unit (sh o h),cost⟩
  have perm := List.mergeSort_perm (xs.map Part.segment) reversedLE
  refine ⟨sorted_sort _,?_,?_⟩
  · intro x hx
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
    exact o.fits (sh o ho)
  · intro i
    unfold shortList
    rw [perm_work perm, work_eq xs i b hb]
    exact (Nat.le_div_iff_mul_le s.pos).mpr (by simpa using load_bound g (b+i))

structure Band (s : Shop) where
  witness : Part s
  batches : List (List (Part s))

def tier (b : Band s) : Tier := ⟨b.witness.nominal,b.batches.map peak⟩
def Valid (C : ℕ) (b : Band s) :=
  BatchKeys b.witness.nominal (D s) b.batches.length ∧
    ∀ xs ∈ b.batches, Good C b.witness.nominal xs

def sortedGroups (xs : List (List (List (Part s)))) := xs.map (List.map shortList)

/-- Given only the batching certificate on compressed parts, the
    weights and the original support now supply the local work bounds,
    nominal type bounds, interval hypotheses and scale parameters. -/
theorem schedule_cost (bands : List (Band s)) (short : List (List (List (Part s))))
    (nonzero : (times s).Nonempty) (pow : K s ≤ 2^e)
    (nd : (bands.map (fun b => b.witness.nominal)).Nodup)
    (valid : ∀ b ∈ bands, Valid C b)
    (unitKeys : BatchKeys 1 (D s) short.length)
    (localGroups : ∀ b ∈ short, ∀ g ∈ b, ShortGroup C g) :
    (∀ b ∈ sortedGroups short, ∀ g ∈ b, RoundSchedule g (paint (A s) g)
      (A s) (W s C/A s+L s)) ∧
    ((bands.map tier).map (fun t => t.times.sum)).sum +
      short.length * groupTime (A s) (W s C) (L s) ≤
      min (times s).card (1+e) * (120*C*B s + 120*(2*(C+1))*B s) := by
  have hh : 0 < (times s).toList.length := by simpa using card_pos.mpr nonzero
  have hn : BatchKeys 1 (D s) (sortedGroups short).length := by
    simpa only [sortedGroups,List.length_map] using unitKeys
  have origin (t) (ht : t ∈ bands.map tier) :
      ∃ x ∈ (times s).toList, t.p = 2 ^ roundExp s x := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨b.witness.duration,Finset.mem_toList.mpr b.witness.source,rfl⟩
  have ht (t) (ht : t ∈ bands.map tier) :
      t.p ∣ D s ∧ BatchKeys t.p (D s) t.times.length ∧
      ∀ x ∈ t.times, x*s.m ≤ t.p*(C*(A s*B s)) := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hk,hc⟩ := valid b hb
    refine ⟨b.witness.divides,by simpa only [tier,List.length_map] using hk,?_⟩
    intro x hx
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx
    exact peak_bound (hc xs hxs)
  have hg (b) (hb : b ∈ sortedGroups short) (g) (h : g ∈ b) :
      GroupBound (A s) (W s C) (L s) g := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp h
    exact group_bound (localGroups y hy xs hx)
  have dist : ((bands.map tier).map Tier.p).Nodup := by
    rw [List.map_map]
    exact nd
  have h := verified_transfer (C:=C) (A:=A s) (B:=B s) (W:=W s C) (L:=L s)
    (bounds s).1 (bounds s).2.1 rfl (D_limits s).2
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _) _ _ _ hh (roundExp s)
    dist origin (fun _ hx => time_le (Finset.mem_toList.mp hx))
    (fun _ _ _ h => minimal h) pow ht hn hg
  refine ⟨h.1,?_⟩
  simpa only [sortedGroups,List.length_map,Finset.length_toList] using h.2

end
end FlowShop.Compression
