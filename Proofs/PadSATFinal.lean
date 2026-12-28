import PadSATTrial
import UniformWorkCheckBase

namespace SharpFlow.Advice.Eliminate.Wiring.Padding.SAT
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers SearchPoly Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000

open UniformWork

variable {D : Class} {m : Native D} {f : Bits → Bool}

/-- Counting the size of the explicit encoding and bounded array iteration
    suffice for the Strings interface used by the CNF compiler. -/
theorem strings_of_check (ops : CheckOps m)
    (measure : m.poly (fun x => W.nat x.mass)) : Strings m := by
  have bound := CheckWork.Small.par.add (CheckWork.Small.par.add CheckWork.Small.par)
  constructor
  · refine ops.loop (n:=W.mass) (F:=fun _ i => seq (List.replicate i .nil))
      bound m.identity measure (m.const .nil) (m.pair (m.const .nil) (m.right m.identity)) ?_ ?_
    · intro s i _
      dsimp only [W.snd]
      rw [List.replicate_succ]
      rfl
    · intro s i hi
      have eq (j : ℕ) : (seq (List.replicate j .nil)).mass = 2*j+1 := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [List.replicate_succ,seq,W.mass,ih,W.mass]
          omega
      dsimp only at hi ⊢
      rw [eq]
      omega
  · intro fuel limit start step F hf hl hs ht init next cap
    have u := m.left m.identity
    have code := m.pair (m.left u) (m.pair (m.right u) (m.right m.identity))
    refine ops.loop (n:=fun x => (fuel x).list.length) (F:=F) bound
      (m.pair hf hl) (m.len hf) (by rw [funext init]; exact hs)
      (m.compose code ht) ?_ ?_
    · exact fun x i _ => (next x i).symm
    · intro x i le
      have h := cap x i
      have u := (fuel x).len_bound
      have v := (limit x).len_bound
      dsimp only at le
      simp only [W.mass]
      omega

theorem single_tuple (ops : Strings m)
    (compute : ∃ g, m.poly g ∧ ∀ b, g (bits b) = .bit (f b)) :
    ∃ p, m.poly p ∧ ∀ xs t,
      (p (.pair (formula xs) (codeList bits t))).ok =
        (F xs).sat [] (recover (ask f (F xs) [] t) [] (n xs)) := by
  obtain ⟨g,hg,run⟩ := compute
  have ok : ∀ b, (g (bits b)).ok = f b := by intro b; rw [run]; rfl
  obtain ⟨p,hp,e⟩ := native_trial (p:=g) ops hg ok
  exact ⟨p,hp,fun xs t => congrArg W.ok (e xs t)⟩

/-- Initial word, its actual prime index, and the complete tagged call.
    w is arbitrary here. The certifier is needed only for correctness. -/
theorem initial_native (ops : Strings m) :
    ∃ p, m.poly p ∧ ∀ xs w, p (.pair (formula xs) (bits w)) =
      .pair (.nat (Prime.row (CNF.word xs).length)) (bits (tag (CNF.word xs) w)) := by
  let ptr := fun i : List Clause × Bits => W.pair (formula i.1) (bits i.2)
  have id := Can.input ops.machine ptr
  have r := (CNF.word_native ops.machine).reindex Prod.fst (d:=ptr) id.fst
  obtain ⟨p,hp,eq⟩ := (row_can r).pair (tag_can (w:=Prod.snd) r id.snd)
  exact ⟨p,hp,fun xs w => eq (xs,w)⟩

theorem native_word (ops : Strings m) :
    ∃ p, m.poly p ∧ ∀ xs, p (formula xs) = bits (CNF.word xs) :=
  CNF.word_native ops.machine

theorem initial_index (ops : Strings m) :
    ∃ p, m.poly p ∧ ∀ xs,
      p (formula xs) = .nat (Prime.row (CNF.word xs).length) :=
  row_can (CNF.word_native ops.machine)

/-- One invocation of the same tagged decision program on the original
    formula and the extracted advice. No tuple, scan or SAT search here. -/
theorem single_word (ops : Strings m)
    (compute : ∃ g, m.poly g ∧ ∀ b, g (bits b) = .bit (f b)) :
    ∃ p, m.poly p ∧ ∀ xs w,
      p (.pair (formula xs) (bits w)) = .bit (f (tag (CNF.word xs) w)) := by
  obtain ⟨g,hg,run⟩ := compute
  obtain ⟨p,hp,eq⟩ := initial_native ops
  exact ⟨_,m.compose (m.right hp) hg,fun xs w => by rw [eq,W.snd,run]⟩

theorem single_correct (spec : covers f) (xs : List Clause) (w : Bits)
    (h : Good (Prime.row (CNF.word xs).length) w) :
    f (tag (CNF.word xs) w) = true ↔ Uniform.SAT xs :=
  (spec (F xs) [] [] (n xs) w h).trans (correct_raw xs)

/-- Compose with any concrete polynomial extractor satisfying the prefix
    specification on the actual public lengths, with no oracle for SAT. -/
theorem compose_extractor (ops : Strings m)
    (compute : ∃ g, m.poly g ∧ ∀ b, g (bits b) = .bit (f b)) (spec : covers f)
    {get : W → W} (fast : m.poly get) {advice : List Clause → Bits}
    (give : ∀ xs, get (formula xs) = bits (advice xs))
    (good : ∀ xs, Good (Prime.row (CNF.word xs).length) (advice xs)) :
    ∃ p, m.poly p ∧ ∀ xs, (p (formula xs)).ok = true ↔ Uniform.SAT xs := by
  obtain ⟨p,hp,eq⟩ := single_word ops compute
  refine ⟨_,m.compose (m.pair m.identity fast) hp,fun xs => ?_⟩
  rw [give,eq,W.ok]
  exact single_correct spec xs _ (good xs)

theorem formula_tag (ops : Strings m)
    (compute : ∃ g, m.poly g ∧ ∀ b, g (bits b) = .bit (f b)) :
    ∃ p, m.poly p ∧ ∀ r w, p (.pair (bits r) (bits w)) =
      .bit (f (word false r.length [] (r ++ w))) := by
  let ptr := fun i : Bits × Bits => W.pair (bits i.1) (bits i.2)
  have id := Can.input ops.machine ptr
  obtain ⟨p,hp,eq⟩ := tag_can (c:=ptr) (M:=ops.machine)
    (v:=Prod.fst) (w:=Prod.snd) id.fst id.snd
  obtain ⟨g,hg,run⟩ := compute
  exact ⟨_,m.compose hp hg,fun r w => by rw [eq (r,w),run]; rfl⟩

#print axioms strings_of_check
#print axioms single_tuple
#print axioms single_word
#print axioms compose_extractor

end SharpFlow.Advice.Eliminate.Wiring.Padding.SAT

