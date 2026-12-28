import UpperGlobal
import UpperStatements

namespace CurrentUpper
open Finset FlowShop FlowShop.Multiscale FlowShop.Compression FlowShop.Whole
noncomputable section
variable {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C] [Fintype C]

/-- Data output by the preprocessing stage. Each field refers only to the
    instance, nominal intervals, partition or initial positions. No signs,
    selected batches, clocks, schedules or approximation ratios are inputs. -/
structure Prepared (s : Shop) (k : ℕ) (u : Blocks I C) where
  item : I → Interval
  initial : I → ℤ
  width : ℕ
  longestShort : ℕ
  pos : 0 < k
  km : k ≤ s.m
  partition : Partition u (1+Nat.clog 2 k)
  zero : ∀ i, 0 ≤ initial i
  cap : ∀ i, (initial i).toNat ≤ 168*k
  small : ∀ i, u.e i < 1+Nat.clog 2 k
  size : 2^(1+Nat.clog 2 k) ≤ 4*k
  nonneg : ∀ i, 0 ≤ u.c i
  total : ∀ l, (∑ i, if l ∈ u.machines i then (2:ℝ)^(u.e i)*u.c i else 0)
      ≤ 2^(1+Nat.clog 2 k)
  reprs : Represents s.p s.m s.n item
  cover : ∀ i l, hits (item i) l ↔ l ∈ u.machines i
  units : ∀ i, ((item i).p:ℝ)*k = (B s:ℝ)*2^(u.e i)*u.c i
  limit : ∀ i, Limit width longestShort (item i)
  short : k*((width-1)*longestShort) ≤ B s
  spacing : separated u (1+Nat.clog 2 k) initial item
  source : ∀ i, (item i).p ∈ heights s
  rounded : ∀ i, u.e i = Nat.clog 2 (((item i).p*k+B s-1)/B s)

omit [Fintype C] [DecidableEq I] in
theorem actual_classes {s : Shop} {k : ℕ} {u : Blocks I C} (d : Prepared s k u) :
    (univ.image u.e).card ≤ min (heights s).card (1+Nat.clog 2 k) := by
  apply le_min
  · let f := fun p => Nat.clog 2 ((p*k+B s-1)/B s)
    have sub : univ.image u.e ⊆ (heights s).image f := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨(d.item i).p,d.source i,(d.rounded i).symm⟩
    exact (card_le_card sub).trans card_image_le
  · have sub : univ.image u.e ⊆ range (1+Nat.clog 2 k) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (d.small i)
    simpa only [card_range] using card_le_card sub

/-- For k=m this gives the machine bound. For k=r+1 the logarithm is
    log₂(r+2), and the same integer output also achieves the h bound.
    Both comparisons extend to every feasible real-time benchmark. -/
theorem from_preparation (li : Balancer) {s : Shop} {k : ℕ} {u : Blocks I C}
    (d : Prepared s k u) (hm : 2 ≤ s.m) :
    ∃ a b, Compose.Schedule s.p a s.m s.n b ∧
      RealTimes.Rectangular s.p (fun i j => a i j) s.m s.n b ∧
      ∀ U : ℝ, (B s:ℝ) ≤ U →
        (b:ℝ) ≤ 3721860 * Legacy.logTwo s.m * U ∧
        (b:ℝ) ≤ 3721860 * min ((heights s).card:ℝ) (Legacy.logTwo ((k:ℝ)+1)) * U := by
  obtain ⟨a,h⟩ := global_schedule li d.partition d.initial d.zero d.cap d.small d.size
    d.nonneg d.total d.item d.pos d.reprs d.cover d.units d.limit d.short d.spacing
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
end CurrentUpper
