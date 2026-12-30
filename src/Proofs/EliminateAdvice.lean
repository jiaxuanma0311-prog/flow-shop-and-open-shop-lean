import EliminateQuery

namespace SharpFlow.Advice
namespace Eliminate

/-- V checks that x is a bad table.  The table uses a bits and a
certificate uses b bits. -/
structure Test where
  V : Net Port
  a : Nat
  b : Nat

namespace Test
variable (T : Test)

def good (x : Bits) : Prop :=
  x.length = T.a ∧ ¬ ∃ z : Bits, z.length = T.b ∧ T.V.run (read x z) = true

def inside : Family (encode T.V T.b).check (T.b + T.V.size) T.a → Net Port :=
  fun D => combined (encode T.V T.b).check (T.b + T.V.size) D.plans

abbrev First := Family (encode T.V T.b).check (T.b + T.V.size) T.a

theorem inside_correct (D : T.First) (x : Bits) (len : x.length = T.a) :
    (T.inside D).run (read x []) = true ↔
    ∃ z : Bits, z.length = T.b ∧ T.V.run (read x z) = true := by
  rw [inside,combined_correct _ _ _ _ (D.accurate x len)]
  simp only [check_sat,encode_correct]

/-- Move the table bits to the existential input block, clearing any
unused bits.  This is the output-negated search circuit. -/
def switch : Port → Port
  | .key i => .bit i
  | .bit _ => .lit false
  | .lit b => .lit b

theorem switch_eval (x : Bits) : read [] x ∘ switch = read x [] := by
  funext a
  cases a <;> simp [switch,read,atBit]

def accept (D : T.First) : Net Port := (T.inside D).neg.rename switch

theorem accept_correct (D : T.First) (x : Bits) (len : x.length = T.a) :
    (T.accept D).run (read [] x) = true ↔ T.good x := by
  rw [accept,Net.run_rename,switch_eval,Net.neg_eval,good,← T.inside_correct D x len]
  cases (T.inside D).run (read x []) <;> simp [len]

def target (D : T.First) : Net Port := (encode (T.accept D) T.a).check

def width (D : T.First) : Nat := T.a + (T.accept D).size

abbrev Second (D : T.First) := Family (T.target D) (T.width D) 0

/-- Every satisfying gate assignment decodes to a good table. -/
theorem decode (D : T.First) (w : Bits) (hw : w.length = T.width D)
    (hit : (T.target D).run (read [] w) = true) :
    T.good (w.take T.a) := by
  rw [target,check_sat] at hit
  have ok := lower_sound (T.accept D) (cap T.a) T.a [] w hit
  have l : (w.take T.a).length = T.a := by simp [hw,width]
  have q := cap_read [] (w.take T.a) (w.drop T.a)
  rw [List.take_append_drop,l] at q
  rw [q] at ok
  exact (T.accept_correct D _ l).mp ok

theorem encode_good (D : T.First) (existsGood : ∃ x, T.good x) :
    ∃ w : Bits, w.length = T.width D ∧ (T.target D).run (read [] w) = true := by
  obtain ⟨x,hx⟩ := existsGood
  simp only [target,check_sat,width,encode_correct]
  exact ⟨x,hx.1,(T.accept_correct D x hx.1).mpr hx⟩

def attempts (D : T.First) (E : T.Second D) : List Bits :=
  E.plans.map (fun p => recover (query p []) [] (T.width D))

def choose (D : T.First) (E : T.Second D) : Bits :=
  let f := fun w => (T.target D).run (read [] w)
  ((T.attempts D E).find? f).getD [] |>.take T.a

theorem choose_correct (D : T.First) (E : T.Second D) (existsGood : ∃ x, T.good x) :
    T.good (T.choose D E) := by
  let f := fun w => (T.target D).run (read [] w)
  have hs := (combined_correct _ _ _ _ (E.accurate [] rfl)).mpr (T.encode_good D existsGood)
  rw [combined_eval, search,List.any_eq_true] at hs
  have hit : ∃ w ∈ T.attempts D E, f w = true := by
    obtain ⟨q,hq,h⟩ := hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,h⟩
  change T.good (((T.attempts D E).find? f).getD [] |>.take T.a)
  cases eq : (T.attempts D E).find? f with
  | none =>
    obtain ⟨w,hw,h⟩ := hit
    exact False.elim ((List.find?_eq_none.mp eq w hw) h)
  | some w =>
    have hw := List.mem_of_find?_eq_some eq
    have ok := List.find?_some eq
    apply T.decode D w _ ok
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    simp [length]

/-- The target input only calls its own advised decider once.  The two
families are used solely on the much shorter gate formulas. -/
def decideWith (D : T.First) (E : T.Second D) (dec : Bits → Bool) : Bool :=
  dec (T.choose D E)

theorem eliminate (D : T.First) (E : T.Second D) (existsGood : ∃ x, T.good x)
    (dec : Bits → Bool) (yes : Prop) (correct : ∀ x, T.good x → (dec x = true ↔ yes)) :
    T.decideWith D E dec = true ↔ yes :=
  correct _ (T.choose_correct D E existsGood)

theorem size_bound (D : T.First) (d : Nat)
    (bound : ∀ t ∈ tuples D.widths, ∀ j, j < T.b + T.V.size → (D.plan t j).size ≤ d) :
    (T.accept D).size ≤ 2^D.widths.sum *
      ((T.b+T.V.size)*(d+1) + T.V.size*13 + 3) + 1 := by
  have gates := D.gates d bound
  rw [encoded_size] at gates
  simp only [accept,inside,Net.size_rename,Net.size_neg]
  exact Nat.add_le_add_right gates 1

theorem target_size (D : T.First) :
    (T.target D).size = (T.accept D).size * 13 := by rw [target,encoded_size]

theorem outer_size (D : T.First) (E : T.Second D) (d : Nat)
    (bound : ∀ t ∈ tuples E.widths, ∀ j, j < T.width D → (E.plan t j).size ≤ d) :
    (combined (T.target D) (T.width D) E.plans).size ≤ 2^E.widths.sum *
      ((T.a + (T.accept D).size)*(d+1) + (T.accept D).size*13 + 3) := by
  have gates := E.gates d bound
  rw [target_size] at gates
  exact gates

end Test

end Eliminate
end SharpFlow.Advice

