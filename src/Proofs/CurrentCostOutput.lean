import CurrentCostPrepare
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Output
def earlier (u v : Interval) := revKey u v = true
instance : DecidableRel earlier := fun u v => inferInstanceAs (Decidable (revKey u v = true))
instance : IsTrans Interval earlier := ⟨by
  unfold earlier revKey
  simp only [decide_eq_true_eq]
  intros; omega⟩
instance : IsTotal Interval earlier := ⟨by
  unfold earlier revKey
  simp only [decide_eq_true_eq]
  intros; omega⟩

/-- Insertion sort, charging one comparison of two fixed-size records per
    examined record, whether or not the search stops at that position. -/
def put (u : Interval) : List Interval → List Interval × ℕ
  | [] => ([u],0)
  | t::l => if earlier u t then (u::t::l,1) else
    let z := put u l
    (t::z.1,z.2+1)

def sort : List Interval → List Interval × ℕ
  | [] => ([],0)
  | t::l =>
    let z := sort l
    let f := put t z.1
    (f.1,z.2+f.2)

theorem put_ok (u : Interval) (l : List Interval) :
    (put u l).1 = List.orderedInsert earlier u l ∧ (put u l).2 ≤ l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons t l ih =>
    simp only [put,List.orderedInsert,List.length_cons]
    split
    · exact ⟨rfl,by simp⟩
    · exact ⟨congrArg (List.cons t) ih.1,Nat.succ_le_succ ih.2⟩

theorem sort_ok (l : List Interval) :
    (sort l).1 = List.insertionSort earlier l ∧ (sort l).2 ≤ l.length^2 := by
  induction l with
  | nil => exact ⟨rfl,by simp [sort]⟩
  | cons t l ih =>
    simp only [sort,List.insertionSort,List.length_cons]
    have h := put_ok t (sort l).1
    rw [ih.1,List.length_insertionSort] at h
    rw [ih.1]
    exact ⟨h.1, (Nat.add_le_add ih.2 h.2).trans (by nlinarith)⟩

theorem sort_perm (l : List Interval) : (sort l).1.Perm l := by
  rw [(sort_ok l).1]
  exact List.perm_insertionSort _ _

theorem sort_pairwise (l : List Interval) :
    (sort l).1.Pairwise (fun u v => revKey u v = true) := by
  rw [(sort_ok l).1]
  exact List.sorted_insertionSort earlier _

/-- The entry of a dynamic-programming row is written once. The recurrence
    reads only the preceding entry in this row and the same column of the
    preceding row. The last component counts row cells, not recursive calls
    to the mathematical specification 'start'. -/
def line (f : ℕ → ℕ) (r : Interval) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => 0,0)
  | t+1 =>
    let a := line f r t
    let y := if 0 < t ∧ r.lo < t then max (f t) (a.1 (t-1)+r.p) else f t
    (fun i => if i = t then y else a.1 i,a.2+1)

theorem line_ok {f g : ℕ → ℕ} (r : Interval) (m : ℕ) (eq : ∀ i < m, f i = g i) :
    (line f r m).2 = m ∧ ∀ i < m, (line f r m).1 i = start g r i := by
  induction m with
  | zero => exact ⟨rfl,by omega⟩
  | succ m ih =>
    have h := ih (fun i l => eq i (by omega))
    refine ⟨congrArg Nat.succ h.1,?_⟩
    intro i hi
    simp only [line]
    split
    next e =>
      subst i
      rw [eq m hi]
      cases m with
      | zero => simp [start]
      | succ m => simp [h.2 m (by omega),start,Nat.lt_succ_iff]
    next e => exact h.2 _ (by omega)

structure Table where
  free : ℕ → ℕ
  entry : ℕ → ℕ → ℕ
  cells : ℕ

/-- 'entry' is a sparse output array, written on the interval of its job. -/
def table (m : ℕ) : List Interval → Table
  | [] => ⟨fun _ => 0,fun _ _ => 0,0⟩
  | r::l =>
    let a := table m l
    let row := line a.free r m
    ⟨fun i => if hits r i then row.1 i+r.p else a.free i,
     fun i j => if r.job = j ∧ hits r i then row.1 i else a.entry i j,
     a.cells+row.2⟩

theorem table_ok (m : ℕ) (l : List Interval) :
    (table m l).cells = l.length*m ∧ ∀ i < m, (table m l).free i = clock l i := by
  induction l with
  | nil => exact ⟨by simp [table],by intros; rfl⟩
  | cons t l ih =>
    have h := line_ok t m ih.2
    simp only [table,ih.1,h.1,List.length_cons,Nat.add_mul,one_mul,true_and]
    intro i hi
    rw [h.2 _ hi,clock,ih.2 i hi]

theorem lookup {m i j : ℕ} (hi : i < m) {l : List Interval}
    (found : ∃ r ∈ l, r.job = j ∧ hits r i) :
    ∃ a r b, l = a ++ r::b ∧ r.job = j ∧ hits r i ∧
      (table m l).entry i j = start (clock b) r i := by
  induction l with
  | nil => simp at found
  | cons t l ih =>
    by_cases h : t.job = j ∧ hits t i
    · refine ⟨[],t,l,rfl,h.1,h.2,?_⟩
      simp only [table,if_pos h]
      exact (line_ok _ _ (table_ok _ _).2).2 _ hi
    · obtain ⟨r,hr,hj,hits⟩ := found
      have mem : r ∈ l := (List.mem_cons.mp hr).resolve_left (by rintro rfl; exact h ⟨hj,hits⟩)
      obtain ⟨a,u,b,e,p,q,v⟩ := ih ⟨r,mem,hj,hits⟩
      exact ⟨t::a,u,b,congrArg (List.cons t) e,p,q,by simp only [table,if_neg h,v]⟩

theorem table_time {A L W : ℕ} (l : List Interval)
    (cap : ∀ x ∈ l, Limit A L x) (load : ∀ i, work l i ≤ W) (i : ℕ) :
    clock (sort l).1 i ≤ W + (A-1)*L := by
  have lim : ∀ x ∈ (sort l).1, Limit A L x :=
    fun x h => cap x ((sort_perm l).mem_iff.mp h)
  rcases CurrentUpper.charge (sort_pairwise l) lim (d:=0) (by intros;omega) i with h|⟨b,_,_,ub,bd⟩
  · omega
  · rw [work_perm (sort_perm l)] at bd
    exact bd.trans (Nat.add_le_add (load b) (Nat.mul_le_mul_right _ (by omega)))

end Output
end
end CurrentUpper.Charged

