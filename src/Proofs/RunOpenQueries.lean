import OpenCost
import RunOpenTheorem

/-! Explicit scan accounting for the sparse incidence maps.
    As in OpenCost the units are visits to bounded-size records.
    Clause values are read by index. No precomputed inverse map
    or constant-time access to an occurrence list is assumed. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

open FlowShop.OpenShop.Global.Assembly.Construction.Work
variable {A : Type}

def selectRun (f : A → Bool) : List A → Timed (List A)
  | [] => ([],0)
  | x::xs =>
    let z := selectRun f xs
    ((if f x then x::z.1 else z.1),z.2+1)

theorem select_spec (f : A → Bool) (xs : List A) :
    (selectRun f xs).1 = xs.filter f ∧ (selectRun f xs).2 = xs.length := by
  induction xs with
  | nil => simp [selectRun]
  | cons x xs ih => cases h : f x <;> simp [selectRun,ih,h]

def rankRun [DecidableEq A] (a : A) : List A → Timed Nat
  | [] => (0,0)
  | x::xs =>
    if a = x then (0,1) else
      let z := rankRun a xs
      (z.1+1,z.2+1)

theorem rank_spec [DecidableEq A] (a : A) (xs : List A) :
    (rankRun a xs).1 = rank a xs ∧ (rankRun a xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [rankRun,rank]
  | cons x xs ih => by_cases h : a = x <;> simp [rankRun,rank,h,ih]

def indexRun : List A → Nat → Timed (Option A)
  | [],_ => (none,0)
  | x::_,0 => (some x,1)
  | _::xs,j+1 =>
    let z := indexRun xs j
    (z.1,z.2+1)

theorem index_spec (xs : List A) (a : Nat) :
    (indexRun xs a).1 = xs[a]? ∧ (indexRun xs a).2 ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [indexRun]
  | cons x xs ih => cases a <;> simp [indexRun,ih]

variable (i j k : Cl n → Var m)

def getUses (v : Var m) :=
  let y := selectRun (fun z => decide (whereAt i j k z = v)) (places n)
  (y.1,y.2 + total n)

theorem uses_spec (v : Var m) :
    (getUses i j k v).1 = uses i j k v ∧
    (getUses i j k v).2 = 2*total n ∧
    (getUses i j k v).1.length ≤ total n := by
  rw [getUses,(select_spec _ _).1,(select_spec _ _).2,places_length]
  exact ⟨rfl,by dsimp; omega,Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq places_length)⟩

def getCount (v : Var m) : Timed Nat :=
  let y := getUses i j k v
  (y.1.length,y.2+y.1.length)

def getSlot (c : Cl n) (p : Port) : Timed Nat :=
  let y := getUses i j k (value i j k c p)
  let z := rankRun (c,p) y.1
  (z.1,z.2+y.2)

def getPlace (v : Var m) (o : Nat) : Timed (Place n) :=
  let y := getUses i j k v
  let z := indexRun y.1 o
  (z.1.getD (⟨0,by omega⟩,0),z.2+y.2)

theorem count_spec (v : Var m) :
    (getCount i j k v).1 = count i j k v ∧ (getCount i j k v).2 ≤ 3*total n := by
  obtain ⟨a,b,c⟩ := uses_spec i j k v
  simp only [getCount,count]
  exact ⟨congrArg List.length a,by omega⟩

theorem slot_spec (c : Cl n) (p : Port) :
    (getSlot i j k c p).1 = slot i j k c p ∧ (getSlot i j k c p).2 ≤ 3*total n := by
  obtain ⟨a,b,h⟩ := uses_spec i j k (value i j k c p)
  have e := Nat.le_trans (rank_spec (c,p) _).2 h
  simp only [getSlot,slot,(rank_spec _ _).1]
  exact ⟨congrArg (rank (c,p)) a,by omega⟩

theorem place_spec (v : Var m) (o : Nat) :
    (getPlace i j k v o).1 = get i j k v o ∧ (getPlace i j k v o).2 ≤ 3*total n := by
  obtain ⟨a,b,h⟩ := uses_spec i j k v
  have e := Nat.le_trans (index_spec _ o).2 h
  simp only [getPlace,get,(index_spec _ _).1]
  exact ⟨by rw [a],by omega⟩

theorem count_le (v : Var m) : count i j k v ≤ total n :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq places_length)

#print axioms slot_spec
#print axioms place_spec

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
