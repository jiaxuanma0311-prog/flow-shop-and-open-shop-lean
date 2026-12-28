import CurrentCostScan
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
omit [DecidableEq C] in
theorem machine_run {u : Blocks I C} {q : ℕ}
    {x : ℕ → I → ℤ} {s : ℕ → C → Bool} (run : Run q (actual u) x s) (nonneg : ∀ i, 0 ≤ u.c i)
    (total : ∀ m, (∑ i, if m ∈ u.machines i then (2:ℝ)^(u.e i) * u.c i else 0) ≤ 2^q) :
    ∀ m a, a ≤ q → ∀ z : ℤ,
      (∑ i, if x a i / 2^a = z then
        (if m ∈ u.machines i ∧ u.e i = a then u.c i else 0) else 0) ≤ 7129 := by
  intro m a ha z
  let sel := fun i => m ∈ u.machines i ∧ u.e i = a
  have htotal : (∑ i, if sel i then u.c i else 0) ≤ 2^(q-a) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
    rw [←pow_add, Nat.add_sub_of_le ha, mul_sum]
    apply le_trans _ (total m)
    apply sum_le_sum
    intro i _
    by_cases hsel : sel i
    · simp only [if_pos hsel, if_pos hsel.1,hsel.2]
      exact le_rfl
    · rw [if_neg hsel,mul_zero]
      split
      · exact mul_nonneg (by positivity) (nonneg i)
      · exact le_rfl
  exact run_bound ha run sel u.c nonneg htotal
    (fun j hj _ => ⟨rfl, actual_index u j _ m a hj⟩) z


theorem materialize {p : ℕ → ℕ → ℕ} {m n : ℕ}
    {u : Blocks I C} {q B k A L : ℕ} {x : ℕ → I → ℤ} {s : ℕ → C → Bool} (run : Run q (actual u) x s)
     (zero : ∀ i, 0 ≤ (x q) i) (cap : ∀ i, ((x q) i).toNat ≤ 168*k)
    (small : ∀ i, u.e i < q) (size : 2^q ≤ 4*k)
    (nonneg : ∀ i, 0 ≤ u.c i)
    (total : ∀ l, (∑ i, if l ∈ u.machines i then (2:ℝ)^(u.e i) * u.c i else 0) ≤ 2^q)
    (v : I → Interval) (pos : 0 < k) (reprs : Represents p m n v)
    (cover : ∀ i l, hits (v i) l ↔ l ∈ u.machines i)
    (units : ∀ i, ((v i).p : ℝ)*k = (B:ℝ)*2^(u.e i)*u.c i)
    (limit : ∀ i, Limit A L (v i)) (short : k*((A-1)*L) ≤ B)
    (spacing : separated u q (x q) v) :
    ∃ starts, Compose.Schedule p starts m n ((univ.image u.e).card * (1240620 * B)) := by
  have bound := machine_run run nonneg total
  have costs : Costs (sequenceAt q u x v) (lengthOf B k A L) := by
    intro z later older b eq i hi
    unfold sequenceAt at eq
    split at eq
    next h =>
      have cc : ∀ t ∈ listed u x z.1 (z.2:ℤ) v, Limit A L t := by
        intro t ht
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp ht
        exact limit l
      exact (batch_schedule _ cc (fun l => real_work pos cover units l (bound l z.1 h z.2))
        later older b eq i hi).1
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


theorem quality {s : Shop} {k : ℕ} {u : Blocks I C}
    (d : Prepared s k u) (hm : 2 ≤ s.m)
    {x : ℕ → I → ℤ} {g : ℕ → C → Bool} (init : x (roundsFor k) = d.initial)
    (run : Run (roundsFor k) (actual u) x g) :
    ∃ a b, Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      ∀ U : ℝ, (B s:ℝ) ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((k:ℝ)+1)) * U := by
  have zero := d.zero
  have cap := d.cap
  have sep := d.spacing
  rw [←init] at zero cap sep
  obtain ⟨a,h⟩ := materialize run zero cap d.small d.size
    d.nonneg d.total d.item d.pos d.reprs d.cover d.units d.limit d.short sep
  refine ⟨a,_,h,real_feasible (s:=s) h,?_⟩
  intro U hu
  let N := (univ.image u.e).card
  have cmp := actual_classes d
  have hn : (N:ℝ) ≤ ((1+Nat.clog 2 k:ℕ):ℝ) :=
    Nat.cast_le.mpr (cmp.trans (min_le_right _ _))
  have hh : (N:ℝ) ≤ (heights s).card :=
    Nat.cast_le.mpr (cmp.trans (min_le_left _ _))
  have bound (z : ℝ) (hz : (N:ℝ) ≤ 3*z) :
      ((N*(1240620*B s):ℕ):ℝ) ≤ 3721860*z*U := by
    push_cast
    have nz : 0 ≤ z := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    calc
      _ ≤ (3*z)*(1240620*(B s:ℝ)) := mul_le_mul_of_nonneg_right hz (by positivity)
      _ = 3721860*z*(B s:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  constructor
  · apply bound
    simpa only [Legacy.logTwo,mul_div_assoc] using hn.trans (classes_log hm d.km)
  · apply bound
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    apply le_min
    · linarith [Nat.cast_nonneg (α:=ℝ) (heights s).card]
    · have hplus := d.pos
      have z := hn.trans (classes_log (n:=k+1) (by omega) (by omega))
      push_cast at z
      simpa only [Legacy.logTwo,mul_div_assoc] using z


end
end CurrentUpper.Charged

