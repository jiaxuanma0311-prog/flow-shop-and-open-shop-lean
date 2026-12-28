import RouteMatchingSolverRational
import CurrentCostOpenNative

namespace SharpFlow.Advice.Eliminate.UniformWork
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers

variable {D : Class} {m : Native D}

/-- Explicit row-major storage, including the delimiters of empty rows. -/
def encQuoteRow (r : Array ℕ) : W := seq (r.toList.map W.nat)

def encDense (a : Quote.Dense) : W := seq (a.toList.map encQuoteRow)

/-- The hypothetical algorithm has a single program, on explicit binary
    integer matrices, with the specified outputs only on the promise.
    No auxiliary operation of the reduction is a field of this premise. -/
def RationalProgram (m : Native D) (f : Quote.Dense → Quote.Rational.Answer) : Prop :=
  ∃ g, m.poly g ∧ ∀ a M n, Quote.Shape M n a → 2 ≤ n → n ≤ M →
    Restricted (Quote.read a) M n →
    g (encDense a) = W.pair (W.nat (f a).numerator) (W.nat (f a).denominator)

namespace Quoting
open Quote.Rational

def row (x : W) (i : ℕ) := x.list[i]?.getD W.nil
def cell (x : W) (i j : ℕ) := ((row x i).list[j]?.getD W.nil).num

theorem row_poly {u : W → W} {i : W → ℕ}
    (hu : m.poly u) (hi : m.poly fun x => W.nat (i x)) :
    m.poly fun x => row (u x) (i x) :=
  m.key hu hi (m.const .nil)

theorem cell_poly {u : W → W} {i j : W → ℕ}
    (hu : m.poly u) (hi : m.poly fun x => W.nat (i x)) (hj : m.poly fun x => W.nat (j x)) :
    m.poly fun x => W.nat (cell (u x) (i x) (j x)) := by
  have h := m.key (row_poly hu hi) hj (m.const .nil)
  exact m.add h (m.const (.nat 0))

theorem enc_size (a : Quote.Dense) : (encDense a).list.length = a.size := by
  simp [encDense]

theorem row_size (a : Quote.Dense) (i : ℕ) :
    (row (encDense a) i).list.length = (a[i]?.getD #[]).size := by
  simp only [row, encDense, list_seq, List.getElem?_map, Array.getElem?_toList]
  cases a[i]? <;> simp [encQuoteRow,W.list]

theorem cols (a : Quote.Dense) : (row (encDense a) 0).list.length = columns a :=
  row_size a 0

theorem at_cell (a : Quote.Dense) (i j : ℕ) : cell (encDense a) i j = Quote.read a i j := by
  simp only [cell,row,encDense,list_seq,List.getElem?_map,Array.getElem?_toList,Quote.read]
  cases a[i]? with
  | none => rfl
  | some r =>
    change ((encQuoteRow r).list[j]?.getD W.nil).num = r[j]?.getD 0
    simp only [encQuoteRow,list_seq,
      List.getElem?_map,Array.getElem?_toList]
    cases r[j]? <;> rfl

def count (u : W) (p : ℕ → Bool) := ((List.range u.list.length).filter p).length

theorem count_poly {u : W → W} {p : W → ℕ → Bool}
    (hu : m.poly u) (hp : m.poly fun x => W.bit (p x.fst x.snd.num)) :
    m.poly fun x => W.nat (count (u x) (p x)) := by
  have t := m.len (m.keep (m.tabs hu 1 0) hp)
  simp only [list_seq,one_mul,Nat.add_zero,W.fst,W.snd,W.ok,List.filter_map,Function.comp_def,
    W.num,List.length_map] at t
  exact t

theorem count_eq (u : W) (p : ℕ → Bool) :
    count u p = ((Finset.range u.list.length).filter fun j => p j = true).card := by
  have e : (List.range u.list.length).toFinset = Finset.range u.list.length := by
    ext j
    simp
  unfold count
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p), List.toFinset_filter,e]

def allIndices (u : W) (p : ℕ → Bool) := decide (count u (fun i => !(p i)) = 0)

theorem all_iff (u : W) (p : ℕ → Bool) :
    allIndices u p = true ↔ ∀ i, i < u.list.length → p i = true := by
  simp [allIndices,count,List.filter_eq_nil_iff]

theorem num_eq {u v : W → ℕ}
    (hu : m.poly fun x => W.nat (u x)) (hv : m.poly fun x => W.nat (v x)) :
    m.poly fun x => W.bit (decide (u x = v x)) := by
  have t := m.eq hu hv
  simp only [W.nat.injEq] at t
  exact t

theorem all_poly {u : W → W} {p : W → ℕ → Bool}
    (hu : m.poly u) (hp : m.poly fun x => W.bit (p x.fst x.snd.num)) :
    m.poly fun x => W.bit (allIndices (u x) (p x)) :=
  num_eq (count_poly (p := fun x i => !(p x i)) hu (m.neg hp)) (m.const (.nat 0))

def inBounds (v t : ℕ) := decide (1 ≤ v) && decide (v ≤ (t^2+1)*t+1)

def rowOK (x : W) (i : ℕ) :=
  let first := row x 0
  decide ((row x i).list.length = first.list.length) &&
    decide (count first (fun j => decide (1 < cell x i j)) = 1) &&
    allIndices first (fun j => inBounds (cell x i j) x.list.length)

def validate (x : W) :=
  let n := (row x 0).list.length
  decide (2 ≤ n) && decide (n ≤ x.list.length) && allIndices x (rowOK x)

theorem rowOK_poly (m : Native D) :
    m.poly fun x => W.bit (rowOK x.fst x.snd.num) := by
  have ctx := m.left m.identity
  have idx := m.add (m.right m.identity) (m.const (.nat 0))
  have first := row_poly (i:=fun _ => 0) ctx (m.const (.nat 0))
  have width := num_eq (m.len (row_poly (i:=fun x => x.snd.num) ctx idx)) (m.len first)
  have ctx' := m.left ctx
  have r := m.add (m.right ctx) (m.const (.nat 0))
  have v := cell_poly (i:=fun x => x.fst.snd.num) (j:=fun x => x.snd.num) ctx' r idx
  have big := m.lt (m.const (.nat 1)) v
  have many := count_poly (p:=fun x j => decide (1 < cell x.fst x.snd.num j))
    first big
  have unique := num_eq many (m.const (.nat 1))
  have t := m.len ctx'
  have one := m.const (.nat 1)
  have bound := m.add (m.mul (m.add (m.mul t t) one) t) one
  have both := m.both (m.le one v) (m.le v bound)
  have every := all_poly (p:=fun x j => inBounds (cell x.fst x.snd.num j) x.fst.list.length)
    first (by
      simp only [inBounds,pow_two]
      exact both)
  exact m.both (m.both width unique) every

theorem validate_poly (m : Native D) :
    m.poly fun x => W.bit (validate x) := by
  have n := m.len (row_poly (i:=fun _ => 0) m.identity (m.const (.nat 0)))
  exact m.both (m.both (m.le (m.const (.nat 2)) n) (m.le n (m.len m.identity)))
    (all_poly (p:=rowOK) m.identity (rowOK_poly m))

theorem rowOK_iff (a : Quote.Dense) (i : ℕ) :
    rowOK (encDense a) i = true ↔ (a[i]?.getD #[]).size = columns a ∧
      (∃! j, j < columns a ∧ 1 < Quote.read a i j) ∧
      ∀ j, j < columns a → 1 ≤ Quote.read a i j ∧ Quote.read a i j ≤ (a.size^2+1)*a.size+1 := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,count_eq,all_iff,cols,row_size,at_cell,
    enc_size,inBounds,and_assoc,←one_long,largeSet,columns]

theorem validate_eq (a : Quote.Dense) : validate (encDense a) = (guard a).1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq,all_iff,cols,enc_size,rowOK_iff]
  unfold Quote.Rational.guard
  dsimp only
  split
  · rename_i h
    simp only [h, true_and,(inspection _ _ _ _).1]
  · rename_i h
    simp [h]

end Quoting
end SharpFlow.Advice.Eliminate.UniformWork

