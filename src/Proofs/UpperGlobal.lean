import UpperAssemble

namespace CurrentUpper
open Finset FlowShop
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

def assigned (u : Blocks I C) (x : ℕ → I → ℤ) (i : I) : Slot :=
  ⟨u.e i, (x (u.e i) i).toNat / 2^(u.e i)⟩

def sequenceAt (q : ℕ) (u : Blocks I C) (x : ℕ → I → ℤ) (v : I → Interval)
    (z : Slot) : List Interval :=
  if z.1 ≤ q then ordered (listed u x z.1 (z.2:ℤ) v) else []

omit [Fintype C] [DecidableEq C] in
theorem present_in_batch {u : Blocks I C} {q : ℕ} {x : ℕ → I → ℤ} {s : ℕ → C → Bool}
    (run : Run q (actual u) x s) (v : I → Interval) (i : I)
    (start : 0 ≤ x q i) (small : u.e i < q) :
    v i ∈ sequenceAt q u x v (assigned u x i) := by
  have nonneg := run_nonnegative run i start _ (Nat.le_of_lt small)
  simp only [sequenceAt,assigned,if_pos (Nat.le_of_lt small)]
  apply (perm _).mem_iff.mpr
  refine List.mem_map.mpr ⟨i,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,?_,rfl⟩),rfl⟩
  rw [Int.natCast_ediv,Int.toNat_of_nonneg nonneg]
  norm_cast

def separated (u : Blocks I C) (q : ℕ) (x₀ : I → ℤ) (v : I → Interval) :=
  ∀ i t, i ≠ t → (v i).job = (v t).job → ∀ a b, hits (v i) a → hits (v t) b → a < b →
    (x₀ i).toNat + 2*2^(u.e t) + reserve (fun j => decide (u.block j i ≠ u.block j t)) q ≤
      (x₀ t).toNat

omit [Fintype C] in
theorem assigned_route {u : Blocks I C} {q : ℕ} {x : ℕ → I → ℤ} {s : ℕ → C → Bool}
    (run : Run q (actual u) x s) (v : I → Interval) (zero : ∀ i, 0 ≤ x q i)
    (small : ∀ i, u.e i < q) (spacing : separated u q (x q) v) : Follows v (assigned u x) := by
  intro i t ne job a b ha hb ab
  left
  exact labels_in_run run i t (zero i) (zero t) (fun j => decide (u.block j i ≠ u.block j t))
    (fun _ _ g => decide_eq_true g) (small i) (small t) (spacing i t ne job a b ha hb ab)

omit [Fintype C] [DecidableEq C] in
theorem occupied {u : Blocks I C} {q k : ℕ} {x : ℕ → I → ℤ} {s : ℕ → C → Bool}
    (run : Run q (actual u) x s) (i : I) (start : 0 ≤ x q i)
    (small : u.e i < q) (cap : (x q i).toNat ≤ 168*k) (size : 2^q ≤ 4*k) :
    assigned u x i ∈ calendar (univ.image u.e) k := by
  apply calendar_mem (mem_image_of_mem u.e (mem_univ i))
  exact bounded_label (run_moving run i start) small cap size

/-- One integral schedule for the original matrix, including zero-time visits.
    The inputs describe the preprocessing (rounded intervals, blocks, initial
    positions), not a schedule or a choice of signs. -/
theorem global_schedule (li : Balancer) {p : ℕ → ℕ → ℕ} {m n : ℕ}
    {u : Blocks I C} {q B k A L : ℕ} (partition : Partition u q)
    (x₀ : I → ℤ) (zero : ∀ i, 0 ≤ x₀ i) (cap : ∀ i, (x₀ i).toNat ≤ 168*k)
    (small : ∀ i, u.e i < q) (size : 2^q ≤ 4*k)
    (nonneg : ∀ i, 0 ≤ u.c i)
    (total : ∀ l, (∑ i, if l ∈ u.machines i then (2:ℝ)^(u.e i) * u.c i else 0) ≤ 2^q)
    (v : I → Interval) (pos : 0 < k) (reprs : Represents p m n v)
    (cover : ∀ i l, hits (v i) l ↔ l ∈ u.machines i)
    (units : ∀ i, ((v i).p : ℝ)*k = (B:ℝ)*2^(u.e i)*u.c i)
    (limit : ∀ i, Limit A L (v i)) (short : k*((A-1)*L) ≤ B)
    (spacing : separated u q x₀ v) :
    ∃ starts, Compose.Schedule p starts m n ((univ.image u.e).card * (1240620 * B)) := by
  obtain ⟨x,s,h,run,localBound⟩ :=
    scheduled_run li partition x₀ nonneg total v pos cover units limit
  subst x₀
  have costs : Costs (sequenceAt q u x v) (lengthOf B k A L) := by
    intro z later older b eq i hi
    unfold sequenceAt at eq
    split at eq
    next h => exact (localBound z.1 h z.2 later older b eq i hi).1
    next => simp at eq
  have member := fun i => occupied run i (zero i) (small i) (cap i) size
  have ready := fun i => present_in_batch run v i (zero i) (small i)
  obtain ⟨starts,ok⟩ :=
    assemble reprs member (assigned_route run v zero small spacing) ready costs
  have scale : ∀ a ∈ univ.image u.e, 2^a ≤ 2*k := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    have hle : 2^(u.e i+1) ≤ (2:ℕ)^q := Nat.pow_le_pow_right (by omega) (small i)
    rw [pow_succ] at hle
    omega
  have bill := calendar_cost pos short _ scale
  exact ⟨starts,fun i j hi hj => (ok.cap i j hi hj).trans bill,ok.route,ok.mutex⟩

end
end CurrentUpper
