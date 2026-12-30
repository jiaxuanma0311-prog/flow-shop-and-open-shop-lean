import UpperRound

namespace CurrentUpper
open Finset FlowShop FlowShop.Multiscale FlowShop.Compression FlowShop.Whole
noncomputable section
namespace RunCuts
variable (s : Shop) (j : ℕ)

/- Fill consecutive width-A intervals from the left. A long operation
   closes the pending short interval, takes one separate block, and
   resets the cursor to a boundary. Unused keys are never emitted. -/
def width := s.m / K s

theorem width_pos : 0 < width s := by
  have a := bounds s
  exact (Nat.le_div_iff_mul_le a.1).2 (by simpa using a.2.1)

theorem width_cover : s.m < 2*K s * width s := by
  have a := Nat.div_add_mod' s.m (K s)
  have b := Nat.mod_lt s.m (bounds s).1
  have c := Nat.le_mul_of_pos_left (K s) (width_pos s)
  change width s * K s + _ = _ at a
  rw [Nat.mul_assoc,Nat.mul_comm (K s)]
  omega

noncomputable def cursor : ℕ → ℕ
  | 0 => 0
  | i+1 => if least s j < s.p i j then (cursor i / width s + 2)*width s
           else cursor i + 1

noncomputable def slot (i : ℕ) := cursor s j (i+1)-1
noncomputable def key (i : ℕ) := slot s j i / width s

theorem advance (i : ℕ) : cursor s j i < cursor s j (i+1) := by
  rw [cursor]
  split
  · have a := Nat.lt_mul_div_succ (cursor s j i) (width_pos s)
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at a
    rw [Nat.add_mul]
    omega
  · omega

theorem grows : StrictMono (cursor s j) := strictMono_nat_of_lt_succ (advance s j)

theorem distinct_slot : StrictMono (slot s j) := by
  intro i a h
  have g : cursor s j (i+1) < cursor s j (a+1) := grows s j (Nat.succ_lt_succ h)
  have p := advance s j i
  unfold slot
  omega

theorem increasing : Monotone (key s j) :=
  fun _ _ h => Nat.div_le_div_right ((distinct_slot s j).monotone h)

theorem budget (i : ℕ) : cursor s j i ≤ i + 2*prior s j i*width s := by
  induction i with
  | zero => simp [cursor]
  | succ i ih =>
    rw [cursor, prior_step]
    split
    · rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.add_mul]
      have a := Nat.div_mul_le_self (cursor s j i) (width s)
      omega
    · simp only [add_zero]
      omega

theorem key_bound {i : ℕ} (hj : j < s.n) (hi : i < s.m) :
    key s j i < 2*K s + 2*r s := by
  have ct : prior s j s.m ≤ r s :=
    le_sup (f:=fun u => prior s u s.m) (mem_range.mpr hj)
  have d := Nat.mul_le_mul_right (width s)
    (Nat.mul_le_mul_left 2 ((prior_mono s j (show i+1 ≤ s.m from hi)).trans ct))
  have b := budget s j (i+1)
  have a := width_cover s
  apply (Nat.div_lt_iff_lt_mul (width_pos s)).mpr
  rw [Nat.add_mul]
  unfold slot
  omega

theorem long_key {i : ℕ} (h : least s j < s.p i j) :
    key s j i = cursor s j i / width s + 1 := by
  unfold key slot
  rw [cursor,if_pos h]
  have p := width_pos s
  apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] <;> omega

theorem long_after {i a : ℕ} (lt : i < a) (h : least s j < s.p a j) :
    key s j i < key s j a := by
  rw [long_key s j h]
  have z : slot s j i ≤ cursor s j a :=
    le_trans (Nat.sub_le _ _) ((grows s j).monotone (show i+1 ≤ a from lt))
  exact Nat.lt_succ_of_le (Nat.div_le_div_right z)

theorem long_before {i a : ℕ} (lt : i < a) (h : least s j < s.p i j) :
    key s j i < key s j a := by
  have g : cursor s j (i+1) < cursor s j (a+1) := grows s j (Nat.succ_lt_succ lt)
  have le : cursor s j (i+1) ≤ slot s j a := by unfold slot; omega
  rw [cursor,if_pos h] at le
  rw [long_key s j h]
  exact (Nat.le_div_iff_mul_le (width_pos s)).2 le

theorem run_short {i a : ℕ} (hi : i < s.m) (ne : i ≠ a)
    (eq : key s j i = key s j a) : s.p i j = least s j := by
  apply le_antisymm _ (least_le hi j)
  by_contra! bad
  rcases lt_or_gt_of_ne ne with h|h
  · exact (long_before s j h bad).ne eq
  · exact (long_after s j h bad).ne eq.symm

noncomputable def members (z : ℕ) :=
  (range s.m).filter (fun i => 0 < s.p i j ∧ key s j i = z)

theorem mem_members {i z : ℕ} :
    i ∈ members s j z ↔ i < s.m ∧ 0 < s.p i j ∧ key s j i = z := by
  simp [members]

theorem member_time {i a z : ℕ} (hi : i ∈ members s j z) (ha : a ∈ members s j z) :
    s.p i j = s.p a j ∧ (i ≠ a → s.p i j = least s j) := by
  by_cases e : i = a
  · simp [e]
  obtain ⟨xi,_,ei⟩ := (mem_members s j).mp hi
  obtain ⟨xa,_,ea⟩ := (mem_members s j).mp ha
  have li := run_short s j xi e (ei.trans ea.symm)
  have la := run_short s j xa (Ne.symm e) (ea.trans ei.symm)
  exact ⟨li.trans la.symm,fun _ => li⟩

theorem contiguous {i a b z : ℕ} (hi : i ∈ members s j z) (ha : a ∈ members s j z)
    (lo : i ≤ b) (up : b ≤ a) : b ∈ members s j z := by
  by_cases eq : i = a
  · rw [show b = i by omega]; exact hi
  have x := (mem_members s j).mp hi
  have y := (mem_members s j).mp ha
  have pos : 0 < least s j := ((member_time s j hi ha).2 eq) ▸ x.2.1
  have hb := up.trans_lt y.1
  exact (mem_members s j).mpr ⟨hb,pos.trans_le (least_le hb j),
    ((increasing s j up).trans y.2.2.le).antisymm (x.2.2.ge.trans (increasing s j lo))⟩

theorem card_width (z : ℕ) : (members s j z).card ≤ width s := by
  refine le_trans ?_ (card_range (width s)).le
  apply card_le_card_of_injOn (fun i => slot s j i % width s)
  · exact fun i _ => mem_range.mpr (Nat.mod_lt _ (width_pos s))
  · intro i hi a ha h
    have ei := ((mem_members s j).mp hi).2.2
    have ea := ((mem_members s j).mp ha).2.2
    unfold key at ei ea
    apply (distinct_slot s j).injective
    have u := Nat.div_add_mod' (slot s j i) (width s)
    have v := Nat.div_add_mod' (slot s j a) (width s)
    change slot s j i % width s = slot s j a % width s at h
    rw [ei,h] at u
    rw [ea] at v
    exact u.symm.trans v

abbrev Piece (s : Shop) :=
  {q : Fin s.n × Fin (2*K s + 2*r s) // (members s q.1 q.2).Nonempty}

namespace Piece
variable {s : Shop} (a : Piece s)
noncomputable def machines := members s a.val.1 a.val.2
theorem present : a.machines.Nonempty := a.property
noncomputable def first := a.machines.min' a.present
noncomputable def last := a.machines.max' a.present
noncomputable def item : Interval := ⟨a.val.1,a.first,a.last,s.p a.first a.val.1⟩

theorem left : a.first ∈ a.machines := min'_mem _ a.present
theorem right : a.last ∈ a.machines := max'_mem _ a.present
theorem positive : 0 < a.item.p := ((mem_members s _).mp a.left).2.1

theorem cover (i : ℕ) : hits a.item i ↔ i ∈ a.machines := by
  constructor
  · exact fun h => contiguous s _ a.left a.right h.1 h.2
  · exact fun h => ⟨min'_le _ _ h,le_max' _ _ h⟩

theorem valid (i : ℕ) (h : i ∈ a.machines) :
    i < s.m ∧ s.p i a.item.job = a.item.p :=
  ⟨((mem_members s _).mp h).1, (member_time s _ h a.left).1⟩

theorem unique (b : Piece s) (i : ℕ) (ha : i ∈ a.machines) (hb : i ∈ b.machines)
    (e : a.item.job = b.item.job) : a = b := by
  have ax := ((mem_members s _).mp ha).2.2
  have bx := ((mem_members s _).mp hb).2.2
  change a.val.1.val = b.val.1.val at e
  rw [e] at ax
  exact Subtype.ext (Prod.ext (Fin.ext e) (Fin.ext (ax.symm.trans bx)))

theorem shape (large : 1 < a.machines.card) :
    a.item.p = least s a.item.job ∧ a.machines.card ≤ s.m / K s := by
  obtain ⟨i,hi,t,ht,ne⟩ := one_lt_card.mp large
  have w := (member_time s _ hi ht).2 ne
  exact ⟨(a.valid i hi).2.symm.trans w,card_width s _ _⟩

end Piece

theorem represent : Represents s.p s.m s.n (@Piece.item s) := by
  intro i j hi hj h
  have mem : i ∈ members s j (key s j i) := (mem_members s j).mpr ⟨hi,h,rfl⟩
  let a : Piece s := ⟨(⟨j,hj⟩,⟨key s j i,key_bound s j hj hi⟩),⟨i,mem⟩⟩
  exact ⟨a,rfl,(a.cover i).mpr mem,(a.valid i mem).2.symm⟩

noncomputable def cuts : Cuts s (K s) (Piece s) where
  item := Piece.item
  machines := Piece.machines
  reprs := represent s
  cover := Piece.cover
  source := fun a => a.val.1.isLt
  some := Piece.present
  valid := Piece.valid
  unique := Piece.unique
  shape := Piece.shape

#print axioms represent

noncomputable def jobParts := univ.filter (fun a : Piece s => a.item.job = j)

theorem parts_count : (jobParts s j).card ≤ 2*K s + 2*r s := by
  refine le_trans ?_ (card_range (2*K s + 2*r s)).le
  apply card_le_card_of_injOn (fun a : Piece s => a.val.2.val)
  · exact fun a _ => mem_range.mpr a.val.2.isLt
  · intro a ha b hb e
    have x := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact Subtype.ext (Prod.ext (Fin.ext x) (Fin.ext e))

theorem total_time (hj : j < s.n) :
    ∑ a ∈ jobParts s j, a.item.p ≤ B s := by
  have inj : Set.InjOn (@Piece.first s) (jobParts s j) := by
    intro a ha b hb eq
    have x := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact a.unique b a.first a.left (eq.symm ▸ b.left) x
  have sub : (jobParts s j).image Piece.first ⊆ range s.m := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (a.valid _ a.left).1
  calc
    _ = ∑ i ∈ (jobParts s j).image Piece.first, s.p i j := by
      rw [sum_image inj]
      exact sum_congr rfl (fun a ha => congrArg (s.p a.first) (mem_filter.mp ha).2)
    _ ≤ ∑ i ∈ range s.m, s.p i j := sum_le_sum_of_subset sub
    _ ≤ B s := job_bound hj

theorem nominal_short (a : Piece s) (short : a.item.p = least s a.item.job) :
    2 ^ roundAt (B s) (K s) a.item.p = 1 := by
  have good := a.positive.trans_le (observed (cuts s) a).2
  have pay : a.item.p * K s ≤ 2^0 * B s := by
    rw [pow_zero,one_mul,mul_comm,short]
    exact (Nat.mul_le_mul_right _ (bounds s).2.1).trans (least_load a.val.1.isLt)
  rw [Nat.eq_zero_of_le_zero ((roundAt_iff good).mpr pay),pow_zero]

theorem area :
    (∑ a ∈ univ.filter (fun a => ((cuts s).item a).job = j),
      2^roundAt (B s) (K s) ((cuts s).item a).p) < 6*K s := by
  change (∑ a ∈ jobParts s j, 2^roundAt (B s) (K s) a.item.p) < _
  by_cases live : (jobParts s j).Nonempty
  · obtain ⟨a,ha⟩ := live
    have good := a.positive.trans_le (observed (cuts s) a).2
    have hj : j < s.n := (mem_filter.mp ha).2 ▸ (show a.item.job < s.n from a.val.1.isLt)
    have ct : (jobParts s j).card < 4*K s := by
      have h := parts_count s j
      unfold K at h ⊢
      omega
    suffices h : (∑ a ∈ jobParts s j, 2^roundAt (B s) (K s) a.item.p) * B s < 6*K s*B s
      from Nat.lt_of_mul_lt_mul_right h
    calc
      _ = ∑ t ∈ jobParts s j, 2^roundAt (B s) (K s) t.item.p * B s := by rw [← sum_mul]
      _ ≤ ∑ t ∈ jobParts s j, (B s + 2*(t.item.p*K s)) :=
        sum_le_sum fun _ _ => roundAt_pay good
      _ = (jobParts s j).card*B s + 2*((∑ t ∈ jobParts s j, t.item.p)*K s) := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←sum_mul]
      _ < 4*K s*B s + 2*(B s*K s) :=
        Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ct good)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (total_time s j hj)))
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp live,sum_empty]
    exact Nat.mul_pos (by decide) (bounds s).1

theorem nominal_area :
    (∑ a ∈ univ.filter (fun a => ((cuts s).item a).job = j),
      2^roundAt (B s) (K s) ((cuts s).item a).p) ≤ 6*K s := (area s j).le

#print axioms area
#print axioms nominal_short

end RunCuts
end
end CurrentUpper
