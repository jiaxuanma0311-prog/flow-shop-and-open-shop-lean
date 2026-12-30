import T1.Doubling

/-! Scans over the array of listed, positive operations. Neither an absent
job nor an unvisited machine requires an iteration. At each occurring
job the minimum is initialized to an actual processing time. -/
namespace FinalT1.Cost
open Finset
variable (s : Shop)

def positiveRecord (i : Fin s.N) : Option s.Op :=
  if h : 0 < s.p i then some ⟨i,h⟩ else none
def records := (List.finRange s.N).filterMap (positiveRecord s)

theorem records_all : (records s).toFinset = univ := by
  ext i
  simp only [List.mem_toFinset,mem_univ,iff_true,records,List.mem_filterMap]
  exact ⟨i.val,List.mem_finRange _,by rw [positiveRecord,dif_pos i.property]⟩

theorem records_once : (records s).Nodup := by
  have only (i : Fin s.N) (x : s.Op) (hx : x ∈ positiveRecord s i) : i = x.val := by
    unfold positiveRecord at hx
    split at hx
    next h => simpa using congrArg Subtype.val (Option.mem_some_iff.mp hx)
    next => contradiction
  exact List.Nodup.filterMap (fun i j x hx hy => (only i x hx).trans (only j x hy).symm)
    (List.nodup_finRange _)

theorem records_len : (records s).length ≤ s.N :=
  (List.length_filterMap_le _ _).trans (by simp)

structure LoadState where
  jobSum : ℕ
  machineSum : ℕ
  count : ℕ
  best : ℕ
  steps : ℕ

def primary (i : s.Op) : List s.Op → LoadState
  | [] => ⟨0,0,0,s.p i.val,6⟩
  | t::ts =>
    let a := primary i ts
    let same := s.job t.val = s.job i.val
    let machine := s.mac t.val = s.mac i.val
    ⟨if same then s.p t.val+a.jobSum else a.jobSum,
     if machine then s.p t.val+a.machineSum else a.machineSum,
     if same then a.count+1 else a.count,
     if same then min (s.p t.val) a.best else a.best, a.steps+28⟩

def countMore (i : s.Op) (threshold : ℕ) : List s.Op → ℕ × ℕ
  | [] => (0,2)
  | t::ts =>
    let a := countMore i threshold ts
    (if s.job t.val = s.job i.val ∧ threshold < s.p t.val then a.1+1 else a.1, a.2+16)

theorem primary_spec (i : s.Op) (ts : List s.Op) (hn : ts.Nodup) :
    let a := primary s i ts
    a.jobSum = (∑ t ∈ ts.toFinset, if s.job t.val = s.job i.val then s.p t.val else 0) ∧
    a.machineSum = (∑ t ∈ ts.toFinset, if s.mac t.val = s.mac i.val then s.p t.val else 0) ∧
    a.count = (∑ t ∈ ts.toFinset, if s.job t.val = s.job i.val then 1 else 0) ∧
    (∀ z, z ≤ a.best ↔ z ≤ s.p i.val ∧
      ∀ t ∈ ts.toFinset, s.job t.val = s.job i.val → z ≤ s.p t.val) ∧
    a.steps = 6 + 28*ts.length := by
  induction ts with
  | nil => simp [primary]
  | cons t ts ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    have absent : t ∉ ts.toFinset := by simpa using no
    obtain ⟨j,m,c,low,cost⟩ := ih nd
    simp only [primary,List.toFinset_cons,sum_insert absent,List.length_cons,forall_mem_insert]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [j]; split <;> simp
    · rw [m]; split <;> simp
    · rw [c]; split <;> omega
    · intro z
      by_cases same : s.job t.val = s.job i.val
      · simp only [same,if_true,le_min_iff,low,true_implies]
        exact and_left_comm
      · simp [same,low]
    · omega

theorem countMore_spec (i : s.Op) (threshold : ℕ) (ts : List s.Op) (hn : ts.Nodup) :
    countMore s i threshold ts =
      ((ts.toFinset.filter fun t => s.job t.val = s.job i.val ∧ threshold < s.p t.val).card,
        2+16*ts.length) := by
  induction ts with
  | nil => simp [countMore]
  | cons t ts ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    have absent : t ∉ ts.toFinset := by simpa using no
    rw [countMore,ih nd,List.toFinset_cons,card_filter,card_filter,sum_insert absent]
    simp only [List.length_cons]
    split <;> congr 1 <;> omega

def atRecord (i : s.Op) : ℕ × ℕ × ℕ × ℕ :=
  let a := primary s i (records s)
  let threshold := if a.count = s.m then a.best else 0
  let b := countMore s i threshold (records s)
  (a.jobSum,a.machineSum,b.1,a.steps+b.2+20)

theorem atRecord_spec (i : s.Op) :
    atRecord s i =
      (∑ t ∈ s.jobs (s.job i.val), s.p t.val,
       ∑ t ∈ s.machines (s.mac i.val), s.p t.val,
       longCount s (s.job i.val),28+44*(records s).length) := by
  obtain ⟨j,m,c,low,cost⟩ := primary_spec s i _ (records_once s)
  rw [records_all,←sum_filter] at j m
  rw [records_all,sum_boole,Nat.cast_id] at c
  simp only [records_all,mem_univ,true_implies] at low
  have last : (if (primary s i (records s)).count = s.m then
      (primary s i (records s)).best else 0) = s.least (s.job i.val) := by
    rw [c,s.least_sparse]
    change (if (s.jobs (s.job i.val)).card = s.m then _ else _) = _
    split
    next full =>
      apply le_antisymm
      · apply le_inf'
        intro t ht
        exact ((low _).1 le_rfl).2 t (mem_filter.mp ht).2
      · apply (low _).2
        exact ⟨inf'_le _ (by simp [Shop.jobs] : i ∈ s.jobs (s.job i.val)),
          fun t h => inf'_le _ (by simp [Shop.jobs,h] : t ∈ s.jobs (s.job i.val))⟩
    next => rfl
  unfold atRecord
  simp only [last,countMore_spec s i _ _ (records_once s),records_all,cost,j,m]
  simp only [longCount,Shop.jobs,Shop.machines,filter_filter]
  simp only [Prod.mk.injEq,true_and]
  omega
end FinalT1.Cost


namespace FinalT1.Cost
open Finset
variable (s : Shop)

/-- One reduction over the positive records. A single scan builds the
record list. The first inner pass updates two sums, a minimum and a count.
The second updates the long-operation count. -/
def loadFold : List s.Op → ℕ × ℕ × ℕ × ℕ
  | [] => (0,0,0,4)
  | i::ts =>
    let a := atRecord s i
    let b := loadFold ts
    (max a.1 b.1,max a.2.1 b.2.1,max a.2.2.1 b.2.2.1,a.2.2.2+b.2.2.2)

theorem loadFold_spec (ts : List s.Op) :
    loadFold s ts =
      (ts.toFinset.sup fun i => ∑ t ∈ s.jobs (s.job i.val), s.p t.val,
       ts.toFinset.sup fun i => ∑ t ∈ s.machines (s.mac i.val), s.p t.val,
       ts.toFinset.sup fun i => longCount s (s.job i.val),
       4+ts.length*(28+44*(records s).length)) := by
  induction ts with
  | nil => simp [loadFold]
  | cons t ts ih =>
    rw [loadFold,atRecord_spec,ih,List.toFinset_cons]
    simp only [sup_insert,List.length_cons,Nat.succ_mul,Prod.mk.injEq,true_and]
    omega

def loadScan : ℕ × ℕ × ℕ :=
  let a := loadFold s (records s)
  (max a.1 a.2.1,a.2.2.1,8*s.N+6+a.2.2.2)

def loadBill := (loadScan s).2.2

theorem loadScan_spec :
    loadScan s = (s.B,s.r,8*s.N+10+(records s).length*(28+44*(records s).length)) := by
  unfold loadScan
  rw [loadFold_spec,records_all,sparseB,sparseR]
  simp only [Prod.mk.injEq,true_and]
  omega

theorem loadBudget :
    loadBill s ≤ pass 10 8 8 8 ((s.N+1)*(s.N+1)) + pass 8 4 6 4 ((s.N+1)*(s.N+1)) := by
  unfold loadBill
  rw [loadScan_spec]
  dsimp only [pass]
  have bound := Nat.mul_le_mul (records_len s)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 44 (records_len s)) 28)
  apply le_trans (Nat.add_le_add_left bound _) _
  nlinarith only [Nat.zero_le s.N,Nat.zero_le (s.N^2)]
end FinalT1.Cost

