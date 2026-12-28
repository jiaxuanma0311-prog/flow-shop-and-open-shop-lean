import RouteMatchingSolverFinite
namespace SharpFlow.Tests.Ports.Numbered.Quote.Rational
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
open Finset

/-- A pass over a row counts nonunit entries, checks the domain and
charges a fixed upper bound per indexed access, test and update. -/
structure Stats where
  long : ℕ
  ok : Bool
  work : ℕ

def rowScan (a : Dense) (i m : ℕ) : ℕ → Stats
  | 0 => ⟨0,true,1⟩
  | n+1 =>
    let old := rowScan a i m n
    let p := read a i n
    ⟨if 1 < p then old.long+1 else old.long,
      old.ok && decide (1 ≤ p ∧ p ≤ (m^2+1)*m+1), old.work+16⟩

def largeSet (a : Dense) (i n : ℕ) := (range n).filter (fun j => 1 < read a i j)

theorem row_scan (a : Dense) (i m n : ℕ) :
    (rowScan a i m n).long = (largeSet a i n).card ∧
    ((rowScan a i m n).ok = true ↔
      ∀ j, j < n → 1 ≤ read a i j ∧ read a i j ≤ (m^2+1)*m+1) ∧
    (rowScan a i m n).work = 16*n+1 := by
  induction n with
  | zero => simp [rowScan,largeSet]
  | succ n ih =>
    rw [rowScan]
    refine ⟨?_,?_,?_⟩
    · change (if _ then _ else _) = _
      rw [ih.1]
      unfold largeSet
      rw [range_add_one,filter_insert]
      change _ = (if 1 < read a i n then insert n (largeSet a i n) else largeSet a i n).card
      split
      · simp [largeSet]
      · rfl
    · simp only [Bool.and_eq_true,decide_eq_true_eq,ih.2.1]
      constructor
      · rintro ⟨h,g⟩ j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|e
        · exact h j e
        · subst j;exact g
      · intro h
        exact ⟨fun j hj => h j (by omega),h n (by omega)⟩
    · dsimp only;omega

theorem one_long (a : Dense) (i n : ℕ) :
    (largeSet a i n).card = 1 ↔ ∃! j, j < n ∧ 1 < read a i j := by
  rw [card_eq_one]
  have eq (j : ℕ) : j ∈ largeSet a i n ↔ j < n ∧ 1 < read a i j := by
    simp [largeSet]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,(eq j).mp (by simp [h]),fun k hk =>
      mem_singleton.mp (h ▸ (eq k).mpr hk)⟩
  · rintro ⟨j,h,uniq⟩
    refine ⟨j,?_⟩
    ext k
    rw [mem_singleton,eq]
    exact ⟨uniq k,fun e => e.symm ▸ h⟩

def inspect (a : Dense) (m n : ℕ) : ℕ → Bool × ℕ
  | 0 => (true,1)
  | i+1 =>
    let old := inspect a m n i
    let row := rowScan a i m n
    let widthOK := decide ((a[i]?.getD #[]).size = n)
    (old.1 && widthOK && decide (row.long = 1) && row.ok,old.2+row.work+7)

theorem inspection (a : Dense) (m n k : ℕ) :
    ((inspect a m n k).1 = true ↔ ∀ i, i < k →
      (a[i]?.getD #[]).size = n ∧
      (∃! j, j < n ∧ 1 < read a i j) ∧
      ∀ j, j < n → 1 ≤ read a i j ∧ read a i j ≤ (m^2+1)*m+1) ∧
    (inspect a m n k).2 = k*(16*n+8)+1 := by
  induction k with
  | zero => simp [inspect]
  | succ k ih =>
    obtain ⟨u,v,w⟩ := row_scan a k m n
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,ih.1,ih.2,u,v,w,one_long]
    constructor
    · constructor
      · rintro ⟨⟨⟨h,e⟩,p⟩,q⟩ i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with b|b
        · exact h i b
        · subst i;exact ⟨e,p,q⟩
      · intro h
        have t := h k (by omega)
        exact ⟨⟨⟨fun i hi => h i (by omega),t.1⟩,t.2.1⟩,t.2.2⟩
    · rw [Nat.succ_mul k (16*n+8)];omega

def columns (a : Dense) := (a[0]?.getD #[]).size

/-- Empty, ragged, out-of-range and nonpromised arrays are rejected
before any call to the assumed algorithm. -/
def guard (a : Dense) : Bool × ℕ :=
  let n := columns a
  if 2 ≤ n ∧ n ≤ a.size then
    let r := inspect a a.size n a.size
    (r.1,r.2+8)
  else (false,8)

theorem columns_eq {m n : ℕ} {a : Dense} (h : Shape m n a) (hm : 0 < m) :
    columns a = n := by
  obtain ⟨row,e,size⟩ := h.2 0 hm
  rw [columns,e]
  exact size

theorem guard_ok {a : Dense} :
    (guard a).1 = true ↔ Shape a.size (columns a) a ∧ 2 ≤ columns a ∧
      columns a ≤ a.size ∧ Eliminate.Restricted (read a) a.size (columns a) := by
  unfold guard
  dsimp only
  split
  · rename_i ht
    dsimp only
    rw [(inspection _ _ _ _).1]
    constructor
    · intro pass
      refine ⟨⟨rfl,?_⟩,ht.1,ht.2,fun i hi => (pass i hi).2⟩
      intro i hi
      have s := (pass i hi).1
      rw [Array.getElem?_eq_getElem hi] at s
      exact ⟨a[i],Array.getElem?_eq_getElem hi,s⟩
    · rintro ⟨shape,_,_,strict⟩ i hi
      obtain ⟨row,e,size⟩ := shape.2 i hi
      exact ⟨by rw [e];exact size,strict i hi⟩
  · rename_i bad
    exact ⟨by intro h;contradiction,fun p => (bad ⟨p.2.1,p.2.2.1⟩).elim⟩

theorem guard_cost {m n : ℕ} {a : Dense} (h : Shape m n a) :
    (guard a).2 ≤ m*(16*n+8)+9 := by
  unfold guard
  dsimp only
  split
  · rename_i ht
    have hs := h.1
    have e := columns_eq h (by omega)
    simp only [(inspection _ _ _ _).2,e,h.1]
    omega
  · dsimp only;omega

#print axioms guard_ok
#print axioms guard_cost
end SharpFlow.Tests.Ports.Numbered.Quote.Rational
