import SearchPolyBase

namespace SharpFlow.Advice.Eliminate.SearchPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
universe u

/-- Binary record length and Cobham's bounded recursion on notation.
The recursion word is a unary string of length (fuel x).list.length.
The bound includes the length of the prefix read so far. It must hold
at every prefix on *every* input word, not only on valid inputs. -/
structure Strings {D : Class} (m : Native D) : Prop where
  tape : m.poly (fun x => seq (List.replicate x.mass .nil))
  brn : ∀ {fuel limit start step} (f : W → ℕ → W),
    m.poly fuel → m.poly limit → m.poly start → m.poly step →
    (∀ x, f x 0 = start x) →
    (∀ x i, f x (i+1) = step (.pair x (.pair (.nat i) (f x i)))) →
    (∀ x i, (f x i).mass ≤ (limit x).list.length + i + 2) →
    m.poly (fun x => f x (fuel x).list.length)

namespace Strings
variable {D : Class} {m : Native D}

theorem drop_eq (xs : List W) (n : ℕ) :
    (suffixes xs)[n]?.getD .nil = seq (xs.drop n) := by
  induction xs generalizing n with
  | nil => simp [suffixes,seq]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

theorem skipN (m : Native D) :
    m.poly (fun x => seq (x.fst.list.drop x.snd.num)) := by
  have h := m.key (m.tails (m.left m.identity)) (m.right m.identity) (m.const .nil)
  simpa only [list_seq,drop_eq] using h

theorem rev_eq (xs : List W) :
    (List.range xs.length).map (fun j => xs[xs.length-(j+1)]?.getD .nil) = xs.reverse := by
  apply List.ext_getElem
  · simp
  · intro i a _
    simp only [List.length_map,List.length_range] at a
    simp only [List.getElem_map,List.getElem_range,List.getElem_reverse,
      List.getElem?_eq_getElem (by omega : xs.length-(i+1) < xs.length),Option.getD_some]
    congr 1
    omega

theorem rev (m : Native D) : m.poly (fun x => seq x.list.reverse) := by
  have arr := m.left m.identity
  have ix := m.sub (m.len arr) (m.add (m.right m.identity) (m.const (.nat 1)))
  have r := m.map (m.tabs m.identity 1 0) (m.key arr ix (m.const .nil))
  simpa only [one_mul,Nat.add_zero,list_seq,List.map_map,Function.comp_def,W.fst,W.snd,
    W.num,rev_eq] using r

theorem firstN (m : Native D) :
    m.poly (fun x => seq (x.fst.list.take x.snd.num)) := by
  have first := m.left m.identity
  have ls := m.compose first (rev m)
  have d := m.sub (m.len first) (m.right m.identity)
  have r := m.compose (m.compose (m.pair ls d) (skipN m)) (rev m)
  have cut (xs : List W) (i : ℕ) : xs.take (xs.length - (xs.length - i)) = xs.take i := by
    rcases le_total i xs.length with a|a
    · rw [Nat.sub_sub_self a]
    · rw [Nat.sub_eq_zero_of_le a,Nat.sub_zero,List.take_length,List.take_of_length_le a]
  simpa only [W.fst,W.snd,W.num,list_seq,List.reverse_drop,List.reverse_reverse,
    List.length_reverse,cut] using r

variable (h : Strings m)
include h

theorem measure {f : W → W} (p : m.poly f) :
    m.poly (fun x => W.nat (f x).mass) := by
  simpa only [list_seq,List.length_replicate] using m.len (m.compose p h.tape)

theorem logTape : m.poly (fun x => W.nat x.num.log2) := by
  have n := m.add m.identity (m.const (.nat 0))
  simpa only [W.mass,W.num,Nat.add_zero,Nat.add_sub_cancel] using
    m.sub (h.measure n) (m.const (.nat 2))

theorem highTape : m.poly (fun x => W.nat (2^(x.num.log2+1))) := by
  have n := m.add m.identity (m.const (.nat 0))
  have fuel := m.compose (m.pair (m.compose n h.tape) (m.const (.nat 1))) (skipN m)
  have step := m.mul (m.right (m.right m.identity)) (m.const (.nat 2))
  have r := h.brn (fun _ i => .nat (2^i)) fuel (m.const .nil) (m.const (.nat 1)) step
    (fun _ => rfl) (by intro x i; simp [W.snd,W.num,pow_succ])
    (by intro x i; simp [W.mass,W.list,Nat.log2_two_pow])
  simpa only [W.fst,W.snd,W.num,list_seq,List.length_drop,List.length_replicate,
    W.mass,Nat.add_zero,Nat.add_sub_cancel] using r

theorem clip {f l : W → W} (a : m.poly f) (b : m.poly l) :
    m.poly (fun x => if (f x).mass ≤ (l x).list.length then f x else .nil) := by
  simpa only [W.num,W.ok,decide_eq_true_eq] using
    m.branch (m.le (h.measure a) (m.len b)) a (m.const .nil)

theorem iterate {fuel limit start step : W → W}
    (u : m.poly fuel) (l : m.poly limit) (a : m.poly start) (t : m.poly step) :
    m.poly (fun x => clocked step x (start x) (limit x).list.length (fuel x).list.length) := by
  apply h.brn (fun x i => clocked step x (start x) (limit x).list.length i) u l (h.clip a l)
    (h.clip t (m.compose (m.left m.identity) l))
  · intro x
    rw [clocked]
  · intro x i
    rw [clocked]
    rfl
  · intro x i
    cases i <;> rw [clocked] <;> split <;> first | omega | (rw [W.mass]; omega)

def machine (h : Strings m) : Machine D where
  toNative := m
  tape := h.tape
  logTape := h.logTape
  highTape := h.highTape
  firstN := firstN m
  skipN := skipN m
  rev := rev m
  iterate := h.iterate

end Strings

#print axioms Strings.machine

end SharpFlow.Advice.Eliminate.SearchPoly

