import UpperPrepared

namespace CurrentUpper
open Finset FlowShop FlowShop.Multiscale FlowShop.Compression FlowShop.Whole
noncomputable section
variable {I C : Type} [Fintype I] [DecidableEq C] {s : Shop} {k : ℕ}

def roundAt (B k p : ℕ) := Nat.clog 2 (Batching.up (p*k) B)
def ratio (B k p : ℕ) : ℝ := ((p:ℝ)*k)/((B:ℝ)*2^roundAt B k p)

theorem roundAt_iff {B k p d : ℕ} (bp : 0 < B) :
    roundAt B k p ≤ d ↔ p*k ≤ 2^d*B := by
  unfold roundAt
  rw [← Nat.le_pow_iff_clog_le (by decide)]
  have h := Batching.ceil_spec (p*k) B bp
  refine ⟨fun t => h.1.trans (Nat.mul_le_mul_right _ t),?_⟩
  intro t
  by_contra! bad
  have r := Nat.mul_le_mul_right B bad
  rw [Nat.succ_mul] at r
  omega

theorem roundAt_cap {B k p : ℕ} (src : p ≤ B) :
    roundAt B k p < 1+Nat.clog 2 k := by
  by_cases pos : 0 < B
  · have ord : roundAt B k p ≤ Nat.clog 2 k := by
      apply (roundAt_iff pos).2
      rw [Nat.mul_comm p]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) src
    omega
  · have bz : B = 0 := by omega
    have z : roundAt B k p = 0 := by simp [roundAt,Batching.up,bz]
    omega

theorem roundAt_pay {B k p : ℕ} (pos : 0 < B) :
    2^roundAt B k p * B ≤ B + 2*(p*k) := by
  cases e : roundAt B k p with
  | zero => simp
  | succ d =>
    have low : 2^d*B < p*k := lt_of_not_ge fun g => by
      have := (roundAt_iff pos).2 g
      omega
    rw [pow_succ,Nat.mul_right_comm]
    omega

theorem roundAt_size {k : ℕ} (pos : 0 < k) : 2^(1+Nat.clog 2 k) ≤ 4*k := by
  cases e : Nat.clog 2 k with
  | zero => simp; omega
  | succ d =>
    have low : 2^d < k := lt_of_not_ge fun t => by
      have g := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp t
      omega
    rw [pow_add,pow_one,pow_succ]
    omega

theorem ratio_units {B k p : ℕ} (src : p ≤ B) :
    (p:ℝ) * k = (B:ℝ)*2^roundAt B k p * ratio B k p := by
  unfold ratio
  by_cases pos : 0 < B
  · rw [mul_div_cancel₀ _ (by positivity)]
  · have z : p = 0 := by omega
    simp [z]

theorem ratio_cap {B k p : ℕ} (src : p ≤ B) : ratio B k p ≤ 1 := by
  unfold ratio
  by_cases pos : 0 < B
  · apply (div_le_one (by positivity)).2
    have h := (roundAt_iff (k:=k) (p:=p) pos).1 le_rfl
    rw [Nat.mul_comm _ B] at h
    exact_mod_cast h
  · have z : p = 0 := by omega
    simp [z]

/-- An interval partition before rounding. The same job may not visit a
    machine twice, and every nonsingleton consists of shortest operations. -/
structure Cuts (s : Shop) (k : ℕ) (I : Type) where
  item : I → Interval
  machines : I → Finset ℕ
  reprs : Represents s.p s.m s.n item
  cover : ∀ i l, hits (item i) l ↔ l ∈ machines i
  source : ∀ i, (item i).job < s.n
  some : ∀ i, (machines i).Nonempty
  valid : ∀ i l, l ∈ machines i → l < s.m ∧ s.p l (item i).job = (item i).p
  unique : ∀ i t l, l ∈ machines i → l ∈ machines t → (item i).job = (item t).job → i = t
  shape : ∀ i, 1 < (machines i).card →
    (item i).p = least s (item i).job ∧ (machines i).card ≤ s.m/k

def measured (d : Cuts s k I) (block : ℕ → I → C) : Blocks I C where
  machines := d.machines
  e := fun i => roundAt (B s) k (d.item i).p
  c := fun i => ratio (B s) k (d.item i).p
  block := block

omit [Fintype I] in
theorem observed (d : Cuts s k I) (i : I) :
    (d.item i).p ∈ heights s ∧ (d.item i).p ≤ B s := by
  obtain ⟨l,h⟩ := d.some i
  obtain ⟨hl,hp⟩ := d.valid i l h
  rw [←hp]
  exact ⟨mem_biUnion.mpr ⟨_,mem_range.mpr (d.source i),mem_image_of_mem _ (mem_range.mpr hl)⟩,
    entry_bound hl (d.source i)⟩

omit [Fintype I] in
theorem ratio_width (d : Cuts s k I) (i : I) :
    ((d.machines i).card:ℝ) * (ratio (B s) k (d.item i).p)^2 ≤ (1:ℝ) := by
  let p := (d.item i).p
  let w := (d.machines i).card
  have src : p ≤ B s := (observed d i).2
  have r : 0 ≤ ratio (B s) k p := by unfold ratio; positivity
  have c := ratio_cap (k:=k) src
  have b : (w:ℝ)*ratio (B s) k p ≤ 1 := by
    by_cases big : 1 < w
    · obtain ⟨low,short⟩ := d.shape i big
      have vol : w*k*p ≤ B s := by
        have sm : w*k ≤ s.m := (Nat.mul_le_mul_right _ short).trans (Nat.div_mul_le_self _ _)
        unfold p
        rw [low]
        exact (Nat.mul_le_mul_right _ sm).trans (least_load (d.source i))
      unfold ratio
      rw [←mul_div_assoc]
      by_cases bp : 0 < B s
      · apply (div_le_one (by positivity)).2
        have l : w*(p*k) ≤ B s*2^roundAt (B s) k p := by
          rw [Nat.mul_comm p,←Nat.mul_assoc]
          exact vol.trans (Nat.le_mul_of_pos_right _ (by positivity))
        exact_mod_cast l
      · have z : p = 0 := by omega
        simp [z]
    · have one : (w:ℝ) ≤ 1 := by exact_mod_cast (show w ≤ 1 by omega)
      exact (mul_le_mul_of_nonneg_right one r).trans (by simpa using c)
  rw [sq,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right b r).trans (by simpa using c)

theorem actual_load (d : Cuts s k I) (l : ℕ) :
    (∑ i ∈ univ.filter (fun i => l ∈ d.machines i), (d.item i).p) ≤ B s := by
  let live := univ.filter fun i => l ∈ d.machines i
  let job := fun i => (d.item i).job
  by_cases hl : l < s.m
  · have inj : Set.InjOn job live := by
      intro i hi t ht eq
      exact d.unique i t l (mem_filter.mp hi).2 (mem_filter.mp ht).2 eq
    have sub : live.image job ⊆ range s.n := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (d.source i)
    calc
      _ = ∑ j ∈ live.image job, s.p l j := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro i hi
        exact (d.valid i l (mem_filter.mp hi).2).2.symm
      _ ≤ ∑ j ∈ range s.n, s.p l j := sum_le_sum_of_subset sub
      _ ≤ B s := machine_bound hl
  · have empty : live = ∅ := by
      ext i
      constructor
      · exact fun hi => False.elim (hl (d.valid i l (mem_filter.mp hi).2).1)
      · intro hi; simp at hi
    change (∑ i ∈ live, (d.item i).p) ≤ _
    simp [empty]

omit [DecidableEq C] in
theorem scaled_load (d : Cuts s k I) (b : ℕ → I → C) (l : ℕ) :
    (∑ i, if l ∈ (measured d b).machines i then
      (2:ℝ)^((measured d b).e i)*(measured d b).c i else 0) ≤ 2^(1+Nat.clog 2 k) := by
  rw [←sum_filter]
  simp only [measured]
  by_cases bp : 0 < B s
  · apply le_trans _ (show (k:ℝ) ≤ 2^(1+Nat.clog 2 k) by
      exact_mod_cast ((Nat.le_pow_clog (by decide : 1 < 2) k).trans
        (Nat.pow_le_pow_right (by decide) (by omega : Nat.clog 2 k ≤ 1+Nat.clog 2 k))))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (B s:ℝ))
    rw [mul_sum]
    simp_rw [← mul_assoc]
    calc
      _ = (∑ i ∈ univ.filter (fun i => l ∈ d.machines i), ((d.item i).p:ℝ))*k := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        exact (ratio_units (observed d i).2).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast actual_load d l) (by positivity)
  · have z : B s = 0 := by omega
    simp [z,ratio]

omit [Fintype I] in
theorem interval_shape (d : Cuts s k I) (hk : 0 < k) (km : k ≤ s.m) (i : I) :
    Limit (s.m/k) (B s/s.m) (d.item i) := by
  let y := d.item i
  have enough : 1 ≤ s.m/k := (Nat.le_div_iff_mul_le hk).2 (by simpa)
  have count {r : ℕ} (h : y.lo+r ≤ y.hi) : r+1 ≤ (d.machines i).card := by
    have sub : (range (r+1)).image (fun j => y.lo+j) ⊆ d.machines i := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have bound := mem_range.mp hj
      exact (d.cover i _).1 (show y.lo ≤ y.lo+j ∧ y.lo+j ≤ y.hi by omega)
    have size := card_le_card sub
    rw [card_image_of_injective _ (fun a b h => Nat.add_left_cancel h),card_range] at size
    exact size
  change y.hi < y.lo+s.m/k ∧ (y.lo < y.hi → y.p ≤ B s/s.m)
  constructor
  · by_contra! bad
    have num := count bad
    have := (d.shape i (by omega)).2
    omega
  · intro h
    have len := (d.shape i (count (r:=1) h)).1
    unfold y
    rw [len]
    exact (Nat.le_div_iff_mul_le s.pos).2 (by rw [mul_comm]; exact least_load (d.source i))

theorem floor_load (s : Shop) (k : ℕ) :
    k*((s.m/k-1)*(B s/s.m)) ≤ B s := by
  rw [←mul_assoc]
  have width : k*(s.m/k-1) ≤ s.m := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)
  exact (Nat.mul_le_mul_right _ width).trans (Nat.mul_div_le _ _)

/-- Remaining input for the shift construction: the combinatorial block
    plan, initial positions, and the space reserved between blocks. -/
structure BlockPlan (d : Cuts s k I) (C : Type) [DecidableEq C] where
  block : ℕ → I → C
  initial : I → ℤ
  job : ∀ j < 1+Nat.clog 2 k, ∀ i t, block j i = block j t → (d.item i).job = (d.item t).job
  weight : ∀ j < 1+Nat.clog 2 k, ∀ b, (∑ i, if block j i = b then
    atScale (roundAt (B s) k (d.item i).p) j else 0) ≤ 1
  zero : ∀ i, 0 ≤ initial i
  cap : ∀ i, (initial i).toNat ≤ 168*k
  spacing : separated (measured d block) (1+Nat.clog 2 k) initial d.item

def asPrepared (d : Cuts s k I) (hk : 0 < k) (km : k ≤ s.m) (plan : BlockPlan d C) :
    Prepared s k (measured d plan.block) where
  item := d.item
  initial := plan.initial
  width := s.m/k
  longestShort := B s/s.m
  pos := hk
  km := km
  partition := ⟨fun j hj i t col l hi ht => d.unique i t l hi ht (plan.job j hj i t col),
    ratio_width d,plan.weight⟩
  zero := plan.zero
  cap := plan.cap
  small := fun i => roundAt_cap (observed d i).2
  size := roundAt_size hk
  nonneg := fun i => by simp only [measured,ratio]; positivity
  total := scaled_load d plan.block
  reprs := d.reprs
  cover := d.cover
  units := fun i => ratio_units (observed d i).2
  limit := interval_shape d hk km
  short := floor_load s k
  spacing := plan.spacing
  source := fun i => (observed d i).1
  rounded := fun _ => rfl

/-- The machine-parameter construction uses exactly one item per positive
    matrix entry, with zero-time visits left for the restoration step. -/
abbrev PositiveEntry (s : Shop) :=
  {v : Fin s.m × Fin s.n // 0 < s.p v.1 v.2}

def singles (s : Shop) : Cuts s s.m (PositiveEntry s) where
  item := fun i => ⟨i.val.2,i.val.1,i.val.1,s.p i.val.1 i.val.2⟩
  machines := fun i => {i.val.1.val}
  reprs := by
    intro a j ha hj hp
    exact ⟨⟨(⟨a,ha⟩,⟨j,hj⟩),hp⟩,rfl,⟨le_rfl,le_rfl⟩,rfl⟩
  cover := by
    intro i l
    simp only [hits,mem_singleton]
    omega
  source := fun i => i.val.2.isLt
  some := fun i => singleton_nonempty _
  valid := by
    intro i l h
    obtain rfl := mem_singleton.mp h
    exact ⟨i.val.1.isLt,rfl⟩
  unique := by
    intro i t l hl ht eq
    exact Subtype.ext (Prod.ext (Fin.ext ((mem_singleton.mp hl).symm.trans (mem_singleton.mp ht)))
      (Fin.ext eq))
  shape := by intro i; simp

def prepare_singles (s : Shop) (plan : BlockPlan (singles s) C) :
    Prepared s s.m (measured (singles s) plan.block) :=
  asPrepared (singles s) s.pos le_rfl plan

end
end CurrentUpper
