import RunOpenFormula

/-! The work bounds are polynomials in the number of variables and
    clauses. The constants and degree of the solver are fixed before
    the formula is given. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work


def PolyBound (f : Nat → Nat → Nat) :=
  ∃ c d : Nat, ∀ m n : Nat, f m n ≤ c * (m + n + 1)^d

variable {f g : Nat → Nat → Nat}

theorem PolyBound.plus (h : PolyBound f) (t : PolyBound g) :
    PolyBound (fun x y => f x y + g x y) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := t
  refine ⟨a+c,b+d,?_⟩
  intro x y
  rw [Nat.add_mul]
  have s : 0 < x+y+1 := Nat.succ_pos _
  exact Nat.add_le_add
    (Nat.le_trans (ha x y) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s (by omega))))
    (Nat.le_trans (hc x y) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s (by omega))))

theorem PolyBound.times (h : PolyBound f) (t : PolyBound g) :
    PolyBound (fun x y => f x y * g x y) := by
  obtain ⟨a,b,ha⟩ := h
  obtain ⟨c,d,hc⟩ := t
  refine ⟨a*c,b+d,?_⟩
  intro x y
  apply Nat.le_trans (Nat.mul_le_mul (ha x y) (hc x y))
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem PolyBound.fixed (c : Nat) : PolyBound (fun _ _ => c) :=
  ⟨c,0,fun _ _ => by simp⟩

theorem PolyBound.power (h : PolyBound f) (d : Nat) :
    PolyBound (fun x y => (f x y)^d) := by
  induction d with
  | zero => simpa using (PolyBound.fixed 1)
  | succ d ih => simpa only [Nat.pow_succ] using ih.times h

theorem poly_first : PolyBound (fun x _ => x) :=
  ⟨1,1,fun _ _ => by simp;omega⟩

theorem poly_second : PolyBound (fun _ y => y) :=
  ⟨1,1,fun _ _ => by simp;omega⟩

theorem poly_nodes (h : PolyBound f) (t : PolyBound g) :
    PolyBound (fun x y => nodeBound (f x y) (g x y)) :=
  ((PolyBound.fixed 3).times h).plus ((PolyBound.fixed 271).times (t.plus (.fixed 1)))

theorem poly_load (h : PolyBound f) : PolyBound (fun x y => loadBudget (f x y)) :=
  (((((PolyBound.fixed 2).times h).plus (h.times h)).plus
    (h.times (h.plus (.fixed 1)))).plus h).plus (.fixed 1)

theorem poly_build (h : PolyBound f) (t : PolyBound g) :
    PolyBound (fun x y => budgetNodes (f x y) (g x y)) := by
  have u := poly_nodes h t
  have p := (PolyBound.fixed 3).times (t.plus (.fixed 1))
  have w := (PolyBound.fixed 3).times u
  have a := (h.times (((PolyBound.fixed 264).times p).plus (.fixed 10))).plus
    ((PolyBound.fixed 2).times u)
  have b := (a.plus h).plus ((PolyBound.fixed 10).times (t.plus (.fixed 1)))
  have c := (u.times (((PolyBound.fixed 81).times p).plus (.fixed 35))).plus
    ((PolyBound.fixed 4).times u)
  have d := poly_load ((PolyBound.fixed 4).times u)
  exact ((((b.plus c).plus w).plus (w.times w))).plus
    (w.times ((w.times (d.plus (.fixed 1))).plus (.fixed 1)))

theorem poly_test (h : PolyBound f) (t : PolyBound g) (c d : Nat) :
    PolyBound (fun x y => costBound (f x y) (g x y) c d) :=
  ((poly_build h t).plus ((PolyBound.fixed c).times
    ((((PolyBound.fixed 3).times (poly_nodes h t)).plus (.fixed 1)).power d))).plus (.fixed 1)

theorem poly_cnf (c d : Nat) :
    PolyBound (fun x y => costBound (dimensions x y).1 (dimensions x y).2 c d) := by
  have a := (poly_first.plus poly_second).plus (.fixed 2)
  exact poly_test ((PolyBound.fixed 2).times a)
    ((((PolyBound.fixed 2).times poly_second).plus (.fixed 1)).plus a) c d

theorem poly_integer_test {solve : Dense → Timed Nat} {a b c d : Nat}
    (ok : Approx solve a b) (strict : 3*a < 4*b)
    (fast : SolverBound solve c d) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ i j k : Cl n → Literal m,
      ((decideCNF i j k solve).1 = true ↔ Satisfiable i j k) ∧
      (decideCNF i j k solve).2 ≤ A*(m+n+1)^B := by
  obtain ⟨A,B,h⟩ := poly_cnf c d
  refine ⟨A,B,?_⟩
  intro m n i j k
  obtain ⟨ans,le⟩ := integer_test i j k ok strict fast
  exact ⟨ans,Nat.le_trans le (h m n)⟩

#print axioms poly_integer_test

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
