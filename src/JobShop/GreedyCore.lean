import JobShop.AssignPrefix

/-! Deterministic first-passing choices for a finite table. The scan visits
every candidate and retains the first one that passes. The pair counter
charges all old entries, including checks that could be short-circuited. -/
namespace JS.Greedy
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type}

structure State (X Y : Type) where
  done : Finset X
  table : X → Y
  trials : ℕ
  pairs : ℕ

abbrev Test (X Y : Type) := X → X → Y → Y → Bool

def accepts (test : Test X Y) (t : State X Y) (x : X) (v : Y) : Bool :=
  t.done.toList.all fun y => test x y v (t.table y)

lemma accepts_iff (test : Test X Y) (t : State X Y) (x : X) (v : Y) :
    accepts test t x v = true ↔ ∀ y ∈ t.done, test x y v (t.table y) = true := by
  simp [accepts,List.all_eq_true]

variable [Fintype Y]

def next (test : Test X Y) (t : State X Y) (x : X) : State X Y :=
  let result := Assign.scan univ.toList (fun v => accepts test t x v = true) (t.table x)
  ⟨insert x t.done, Function.update t.table x result.1, t.trials + result.2,
    t.pairs + result.2 * t.done.card⟩

def fill (test : Test X Y) (init : Y) (xs : List X) : State X Y :=
  xs.foldl (next test) ⟨∅,fun _ => init,0,0⟩

lemma append_one (test : Test X Y) (init : Y) (xs : List X) (x : X) :
    fill test init (xs ++ [x]) = next test (fill test init xs) x := by
  simp [fill]

lemma done_eq (test : Test X Y) (init : Y) (xs : List X) :
    (fill test init xs).done = xs.toFinset := by
  induction xs using List.reverseRecOn with
  | nil => simp [fill]
  | append_singleton xs x ih =>
    rw [append_one]
    ext y
    simp [next,ih,or_comm]

def Available (test : Test X Y) : Prop :=
  ∀ x (s : Finset X) (f : X → Y), ∃ v, ∀ y ∈ s, test x y v (f y) = true

def Compatible (test : Test X Y) (t : State X Y) : Prop :=
  ∀ x ∈ t.done, ∀ y ∈ t.done, x ≠ y → test x y (t.table x) (t.table y) = true

theorem next_compatible (test : Test X Y)
    (sym : ∀ x y u v, test x y u v = true → test y x v u = true)
    (fresh : Available test) (t : State X Y) (x : X) (ok : Compatible test t) :
    Compatible test (next test t x) := by
  obtain ⟨v,hv⟩ := fresh x t.done t.table
  let pass := fun w => accepts test t x w = true
  let a := (Assign.scan univ.toList pass (t.table x)).1
  have ha : ∀ y ∈ t.done, test x y a (t.table y) = true :=
    (accepts_iff _ _ _ _).mp (Assign.scan_ok (ok := pass) (entries := univ.toList)
      (t.table x) ⟨v,by simp,(accepts_iff _ _ _ _).mpr hv⟩)
  intro y hy z hz ne
  change test y z (Function.update t.table x a y) (Function.update t.table x a z) = true
  simp only [next,mem_insert] at hy hz
  by_cases ey : y = x
  · subst y
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact ha z (hz.resolve_left ne.symm)
  rw [Function.update_of_ne ey]
  by_cases ez : z = x
  · subst z
    rw [Function.update_self]
    exact sym _ _ _ _ (ha y (hy.resolve_left ey))
  rw [Function.update_of_ne ez]
  exact ok y (hy.resolve_left ey) z (hz.resolve_left ez) ne

theorem fill_ok (test : Test X Y)
    (sym : ∀ x y u v, test x y u v = true → test y x v u = true)
    (fresh : Available test) (init : Y) (xs : List X) :
    Compatible test (fill test init xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [fill,Compatible]
  | append_singleton xs x ih =>
    rw [append_one]
    exact next_compatible test sym fresh _ _ ih

variable [Fintype X]

def run (test : Test X Y) (init : Y) := fill test init univ.toList

theorem run_ok (test : Test X Y)
    (sym : ∀ x y u v, test x y u v = true → test y x v u = true)
    (fresh : Available test) (init : Y) :
    let f := (run test init).table
    ∀ x y, x ≠ y → test x y (f x) (f y) = true := by
  have h := fill_ok test sym fresh init (univ : Finset X).toList
  simpa only [Compatible,done_eq,toList_toFinset,mem_univ,forall_const,run] using h

theorem counts (test : Test X Y) (init : Y) :
    (run test init).trials = Fintype.card X * Fintype.card Y ∧
    (run test init).pairs ≤ Fintype.card X ^ 2 * Fintype.card Y := by
  have h (xs : List X) :
      (fill test init xs).trials = xs.length * Fintype.card Y ∧
      (fill test init xs).pairs ≤ xs.length * Fintype.card X * Fintype.card Y := by
    induction xs using List.reverseRecOn with
    | nil => simp [fill]
    | append_singleton xs x ih =>
      rw [append_one]
      simp only [next,Assign.scan,length_toList,card_univ,List.length_append,
        List.length_singleton,ih.1]
      constructor
      · ring
      · apply (Nat.add_le_add ih.2 (Nat.mul_le_mul_left _ (card_le_univ _))).trans
        exact le_of_eq (by ring)
  simpa [run,sq] using h univ.toList

end
end JS.Greedy
