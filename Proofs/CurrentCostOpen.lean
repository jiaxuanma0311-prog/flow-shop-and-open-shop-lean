import OpenCurrent

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

/-- Positive and negative occurrences may use arbitrary natural number names.
The input has three columns of q = n+1 literals; its size is independent of
the largest name, in the unit-cost indexed-record model. -/
abbrev Column (n : Nat) := Cl n → Nat × Bool

variable {n : Nat}

def holds (x : Nat → Prop) (entry : Nat × Bool) :=
  if entry.2 then ¬ x entry.1 else x entry.1

def sat3 (a b c : Column n) : Prop :=
  ∃ x : Nat → Prop, ∀ i, holds x (a i) ∨ holds x (b i) ∨ holds x (c i)

def names (u : Column n) := List.ofFn (fun i => (u i).1)
def pool (a b c : Column n) := names a ++ names b ++ names c
abbrev width (n : Nat) := 3*(n+1)

theorem pool_size (a b c : Column n) : (pool a b c).length = width n := by
  simp only [pool,names,List.length_append,List.length_ofFn,width]
  omega

def numberRun (n : Nat) (xs : List Nat) (p : Nat × Bool) : Timed (Literal (width n)) :=
  let v := rankRun p.1 xs
  ((⟨v.1 % width n,Nat.mod_lt _ (by unfold width; omega)⟩,p.2),v.2+1)

def columnRun (xs : List Nat) (u : Column n) : Timed (Array (Literal (width n))) :=
  let r := walk (fun i => numberRun n xs (u i)) (allFin (n+1))
  (r.1.toArray,r.2+r.1.length)

def atRow (arr : Array (Literal (width n))) (i : Cl n) :=
  arr[i.val]?.getD (⟨0,by unfold width;omega⟩,false)

theorem row_spec (xs : List Nat) (u : Column n) (i : Cl n) :
    atRow (columnRun xs u).1 i = (numberRun n xs (u i)).1 := by
  simp only [columnRun,walk_values,allFin,atRow,List.getElem?_toArray,
    List.getElem?_map,List.getElem?_ofFn,i.isLt,dif_pos,Option.map_some,Option.getD_some]
  rfl

theorem col_cost (xs : List Nat) (u : Column n) :
    (columnRun xs u).2 ≤ (n+1)*(xs.length+2)+(n+1) := by
  have t := walk_cost (fun i => numberRun n xs (u i)) (allFin (n+1))
    (b:=xs.length+1) (fun i => Nat.add_le_add_right (rank_spec (u i).1 xs).2 1)
  simp only [columnRun,walk_values,List.length_map,allFin_length] at t ⊢
  exact Nat.add_le_add_right t _

theorem inverse (xs : List Nat) (h : xs.length = width n)
    (p : Nat × Bool) (mem : p.1 ∈ xs) :
    xs[(numberRun n xs p).1.1.val]? = some p.1 := by
  obtain ⟨lt,get⟩ := rank_hit mem
  rw [h] at lt
  simp only [numberRun,(rank_spec _ _).1,Nat.mod_eq_of_lt lt,get]


def column (xs : List Nat) (u : Column n) := atRow (columnRun xs u).1

theorem compact (a b c : Column n) :
    let xs := pool a b c
    Satisfiable (column xs a) (column xs b) (column xs c) ↔ sat3 a b c := by
  intro xs
  constructor
  · rintro ⟨x,h⟩
    let y := fun t => x (numberRun n xs (t,false)).1.1
    have eq (u : Column n) (i : Cl n) :
        holds y (u i) = meaning x (column xs u i) := by
      unfold column
      rw [row_spec]
      rfl
    exact ⟨y,fun i => by rw [eq,eq,eq];exact h i⟩
  · rintro ⟨x,h⟩
    let y := fun t : Var (width n) => x (xs[t.val]?.getD 0)
    have eq (u : Column n) (i : Cl n) (mem : (u i).1 ∈ xs) :
        meaning y (column xs u i) = holds x (u i) := by
      unfold column
      rw [row_spec]
      simp only [meaning,y,inverse xs (pool_size a b c) (u i) mem]
      rfl
    have used (u : Column n) (i : Cl n) : (u i).1 ∈ names u := List.mem_ofFn.mpr ⟨i,rfl⟩
    refine ⟨y,?_⟩
    intro i
    rw [eq a i (by simp [xs,pool,used]),eq b i (by simp [xs,pool,used]),
      eq c i (by simp [xs,pool,used])]
    exact h i


/-- Materialize compacted arrays once.  Three column reads together with
the two appends cost at most three visits per name in the initial pool.
The remaining scans and matrix construction use the existing record meter. -/
def transform (a b c : Column n) : Timed Dense :=
  let xs := pool a b c
  let x := columnRun xs a
  let y := columnRun xs b
  let z := columnRun xs c
  let matrix := fromFormula (atRow x.1) (atRow y.1) (atRow z.1)
  (matrix.1,3*xs.length+x.2+y.2+z.2+matrix.2)

theorem output (a b c : Column n) :
    ∃ (d : Nat) (Q : Array2 d), d ≤ 5781*(n+1) ∧ FiniteBalanced Q ∧
      (transform a b c).1 = rows Q ∧
      (transform a b c).2 ≤ 873*(4384*(n+1))^4 ∧
      (sat3 a b c → Opt Q 6) ∧ (¬sat3 a b c → Opt Q 8) := by
  let xs := pool a b c
  obtain ⟨d,Q,sz,bal,out,w,yes,no⟩ := cnf_full (column xs a) (column xs b) (column xs c)
  have equiv := compact a b c
  refine ⟨d,Q,by unfold width at sz;omega,bal,out,?_,
    fun h => yes (equiv.mpr h),fun h => no (fun t => h (equiv.mp t))⟩
  have len : xs.length = 3*(n+1) := pool_size a b c
  have bound := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl (3*xs.length)) (col_cost xs a)) (col_cost xs b))
    (col_cost xs c)) w
  apply bound.trans
  rw [len,show 1096*(width n+n+1) = 4384*(n+1) by unfold width;omega]
  have grow : (4384*(n+1))^2 ≤ (4384*(n+1))^4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith only [grow, Nat.le_of_lt (Nat.succ_pos n), Nat.zero_le n, Nat.zero_le (n^2)]

/-- Black-box transfer for an untimed gap decision function.  There is
one call on exactly the matrix emitted by the reduction. -/
theorem classify (judge : Dense → Bool)
    (ok : ∀ d (Q : Array2 d), FiniteBalanced Q →
      (Opt Q 6 → judge (rows Q) = true) ∧ (Opt Q 8 → judge (rows Q) = false))
    (a b c : Column n) :
    judge (transform a b c).1 = true ↔ sat3 a b c := by
  obtain ⟨d,Q,_,bal,out,_,yes,no⟩ := output a b c
  rw [out]
  obtain ⟨left,right⟩ := ok d Q bal
  refine ⟨?_,fun h => left (yes h)⟩
  intro h
  by_contra bad
  exact Bool.noConfusion (h.symm.trans (right (no bad)))

/-- The threshold test needs only a feasible value and its approximation
guarantee on the two promised optima. -/
theorem approximate (solve : Dense → ℝ) {ρ : ℝ} (strict : ρ < 4/3)
    (ok : ∀ d (Q : Array2 d), FiniteBalanced Q → ∀ T : ℝ,
      (T = 6 ∨ T = 8) → Opt Q T →
      (∃ s, Schedule Q (solve (rows Q)) s) ∧ solve (rows Q) ≤ ρ*T)
    (a b c : Column n) :
    solve (transform a b c).1 < 8 ↔ sat3 a b c := by
  obtain ⟨d,Q,_,bal,out,_,yes,no⟩ := output a b c
  rw [out]
  constructor
  · intro h
    by_contra bad
    have opt := no bad
    exact (not_lt_of_ge ((opt _).mp (ok d Q bal 8 (.inr rfl) opt).1)) h
  · intro h
    linarith only [strict,(ok d Q bal 6 (.inl rfl) (yes h)).2]

#print axioms output
#print axioms classify
#print axioms approximate

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
