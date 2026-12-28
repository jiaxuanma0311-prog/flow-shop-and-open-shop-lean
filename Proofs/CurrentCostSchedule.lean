import CurrentCostBuild
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Output
variable {s : Shop} {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (d : Cuts s k I) (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
  {ω M : ℝ} (o : Solver ω M)

theorem computed {x : ℕ → I → ℤ} (km : k ≤ s.m) (hm : 2 ≤ s.m)
    (ok : follows o d hk area x) :
    let u := data d hk area
    let a := starts d u x
    let b := makespan d u x
    Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      ∀ U : ℝ, (B s:ℝ) ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((k:ℝ)+1)) * U := by
  intro u a b
  let p := asPrepared d hk km (Greedy.plan d hk area)
  have zero := p.zero
  have cap := p.cap
  have sep := p.spacing
  have init : x (1+Nat.clog 2 k) = p.initial := ok.1
  rw [←init] at zero cap sep
  have run := ok.2
  have bound := machine_run run p.nonneg p.total
  have incl : active u x ⊆ calendar (univ.image u.e) k := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact occupied run i (zero i) (p.small i) (cap i) p.size
  have present (i) : d.item i ∈ seq d u x (assigned u x i) := by
    apply (sort_perm _).mem_iff.mpr
    have h := run_nonnegative run i (zero i) _ (p.small i).le
    change 0 ≤ x (u.e i) i at h
    refine List.mem_map.mpr ⟨i,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,?_,rfl⟩),rfl⟩
    simp only [assigned,Int.natCast_ediv,Int.toNat_of_nonneg h]
    norm_cast
  have valid : Compose.Schedule s.p a s.m s.n b :=
    assemble_table d u x present (assigned_route run d.item zero p.small sep)
  have fee (z) (hz : z ∈ active u x) :
      duration d u x z ≤ lengthOf (B s) k p.width p.longestShort z := by
    have lt : z.1 ≤ roundsFor k := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (p.small i).le
    have cc : ∀ t ∈ batch d u x z, Limit p.width p.longestShort t := by
      intro t ht
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp ht
      exact p.limit l
    apply Finset.sup_le
    intro i hi
    rw [(table_ok _ _).2 _ (mem_range.mp hi)]
    exact table_time _ cc (fun l => real_work hk d.cover p.units l (bound l z.1 lt z.2)) i
  have scale : ∀ a ∈ univ.image u.e, 2^a ≤ 2*k := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    have hle : 2^(u.e i+1) ≤ (2:ℕ)^(roundsFor k) := Nat.pow_le_pow_right (by omega) (p.small i)
    rw [pow_succ] at hle
    have small : 2^roundsFor k ≤ 4*k := p.size
    omega
  have total : b ≤ (univ.image u.e).card * (1240620 * B s) :=
    (sum_le_sum fee).trans ((sum_le_sum_of_subset incl).trans
      (calendar_cost hk p.short _ scale))
  refine ⟨valid,real_feasible (s:=s) valid,?_⟩
  intro U hu
  have le : (b:ℝ) ≤ (((univ.image u.e).card * (1240620 * B s):ℕ):ℝ) := by exact_mod_cast total
  let N := (univ.image u.e).card
  have cmp := actual_classes p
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
  · apply le.trans
    apply bound
    simpa only [Legacy.logTwo,mul_div_assoc] using hn.trans (classes_log hm km)
  · apply le.trans
    apply bound
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    apply le_min
    · linarith [Nat.cast_nonneg (α:=ℝ) (heights s).card]
    · have hplus := hk
      have z := hn.trans (classes_log (n:=k+1) (by omega) (by omega))
      push_cast at z
      simpa only [Legacy.logTwo,mul_div_assoc] using z



end Output
end
end CurrentUpper.Charged

