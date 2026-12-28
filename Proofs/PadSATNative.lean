import PadSATCore

namespace SharpFlow.Advice.Eliminate.Wiring.Padding.SAT
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers SearchPoly Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000


variable {D : Class} {m : Native D} {M : Machine D}
  {X : Type} {c : X → W} {l : X → List Clause} {v : X → Bits}
  {k : X → ℕ} {t : X → List Bits}

theorem request_can (h : Can M c (fun i => formula (l i)))
    (hv : Can M c (fun i => bits (v i)))
    (hk : Can M c (fun i => W.nat (k i))) (bk : Bound M c k) :
    Can M c (fun i => bits (request (l i) (v i) (k i))) :=
  input_can (A:=fun i => F (l i)) (x:=fun _ => []) ((code_can M).reindex l h)
    (Can.const _ _ (bits [])) hv hk bk

noncomputable def tagged (xs : List Clause) (t : List Bits) (v : Bits) (k : ℕ) :=
  let r := request xs v k
  tag r (select r t)

theorem ask_eq (f : Bits → Bool) (xs : List Clause) (t : List Bits) (v : Bits) (k : ℕ) :
    ask f (F xs) [] t v k = f (tagged xs t v k) := rfl

theorem tagged_can (h : Can M c (fun i => formula (l i)))
    (ht : Can M c (fun i => codeList bits (t i)))
    (hv : Can M c (fun i => bits (v i)))
    (hk : Can M c (fun i => W.nat (k i))) (bk : Bound M c k) :
    Can M c (fun i => bits (tagged (l i) (t i) (v i) (k i))) := by
  have r := request_can h hv hk bk
  exact tag_can r (select_can r ht)

theorem widths_can (M : Machine D) :
    Can M formula (fun xs => codeList W.nat (widths (Q xs))) := by
  let js := fun xs => List.range (Prime.slots (Q xs))
  have j := Can.item M formula js W.nat
  have b := (Q_can M).slots.range (Q_budget M).slots
  apply b.map W.nat (fun _ i => CheckWork.numX i)
  apply (j.dimVal CheckWork.dX).congr
  intro i
  exact congrArg W.nat (CheckWork.dimX i.a)

def prep (xs : List Clause) :=
  W.pair (fm (F xs)) (.pair (bits (F xs).code)
    (.pair (.nat (n xs)) (.pair (.nat (Q xs))
      (.pair (bits (request xs [] (n xs))) (codeList W.nat (widths (Q xs)))))))

/-- The record provides the actual formula, serialized formula, free plus
    gate variable count, maximum request length, initial request and the
    array of advice widths. -/
theorem native_prep (ops : Strings m) :
    ∃ p, m.standard.poly p ∧ ∀ xs, p (formula xs) = prep xs :=
  (F_can ops.machine).pair ((code_can ops.machine).pair ((n_can ops.machine).pair
    ((Q_can ops.machine).pair ((CNF.word_native ops.machine).pair (widths_can ops.machine)))))

theorem native_sat (ops : Strings m) :
    ∃ p, m.standard.poly p ∧ ∀ xs w,
      p (.pair (formula xs) (bits w)) = .bit ((F xs).sat [] w) := by
  let ptr := fun j : List Clause × Bits => W.pair (formula j.1) (bits j.2)
  have id := Can.input ops.machine ptr
  have a := sat_can (A:=fun i : List Clause × Bits => F i.1) (x:=fun _ => []) (w:=Prod.snd)
    ((F_can ops.machine).reindex Prod.fst (d:=ptr) id.fst)
    (Can.const _ _ (bits [])) id.snd
  obtain ⟨p,hp,eq⟩ := a
  exact ⟨p,hp,fun xs w => eq (xs,w)⟩

/-- Select by the actual request length. Even a malformed tuple is
    handled by a total program returning the prescribed default. -/
theorem native_select (ops : Strings m) :
    ∃ p, m.standard.poly p ∧ ∀ r t,
      p (.pair (bits r) (codeList bits t)) =
        .pair (.nat (Prime.row r.length)) (.pair (bits (select r t)) (bits (tag r (select r t)))) := by
  let ptr := fun j : Bits × List Bits => W.pair (bits j.1) (codeList bits j.2)
  have id := Can.input ops.machine ptr
  have r : Can ops.machine ptr (fun i => bits i.1) := id.fst
  have y := select_can (t:=Prod.snd) r id.snd
  obtain ⟨p,hp,eq⟩ := (row_can r).pair (y.pair (tag_can r y))
  exact ⟨p,hp,fun r t => eq (r,t)⟩

def queryInput (xs : List Clause) (t : List Bits) (v : Bits) (k : ℕ) :=
  W.pair (formula xs) (.pair (codeList bits t) (.pair (bits v) (.nat k)))

/-- k is binary here. The actual trials all have k ≤ n. For arbitrary
    malformed inputs the program still has the native polynomial bound. -/
theorem native_query (ops : Strings m) :
    ∃ p, m.standard.poly p ∧ ∀ xs t v k, k ≤ n xs →
      p (queryInput xs t v k) = .pair (bits (request xs v k)) (bits (tagged xs t v k)) := by
  let I := {j : List Clause × List Bits × Bits × ℕ // j.2.2.2 ≤ n j.1}
  let ptr := fun j : I => queryInput j.val.1 j.val.2.1 j.val.2.2.1 j.val.2.2.2
  have u := Can.input ops.machine ptr
  have a : Can ops.machine ptr (fun i => formula i.val.1) := u.fst
  have t : Can ops.machine ptr (fun i => codeList bits i.val.2.1) := u.snd.fst
  have v : Can ops.machine ptr (fun i => bits i.val.2.2.1) := u.snd.snd.fst
  have k : Can ops.machine ptr (fun i => W.nat i.val.2.2.2) := u.snd.snd.snd
  have b : Bound ops.machine ptr (fun i => i.val.2.2.2) :=
    ((n_budget ops.machine).reindex (fun i : I => i.val.1) a).mono (fun i => i.property)
  obtain ⟨p,hp,eq⟩ := (request_can a v k b).pair (tagged_can a t v k b)
  exact ⟨p,hp,fun xs t v k h => eq ⟨(xs,t,v,k),h⟩⟩

#print axioms native_prep
#print axioms native_sat
#print axioms native_select
#print axioms native_query

end SharpFlow.Advice.Eliminate.Wiring.Padding.SAT

