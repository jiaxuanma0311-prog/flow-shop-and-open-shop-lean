import PadSATBase

namespace SharpFlow.Advice.Eliminate.Wiring.Padding.SAT
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers SearchPoly Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000

universe u
variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}
  {p : X → Port} {A : X → Formula} {e : X → Equation}
  {x v w : X → Bits} {k : X → ℕ} {t : X → List Bits}

theorem read_can (hp : Can M c (fun i => port (p i)))
    (hx : Can M c (fun i => bits (x i))) (hw : Can M c (fun i => bits (w i))) :
    Can M c (fun i => W.bit (read (x i) (w i) (p i))) := by
  have d := Can.const M c (.bit false)
  exact hp.portCase (f:=fun i j => W.bit (read (x i) (w i) j))
    hp.snd.ok (hx.key hp.snd.num (d:=fun _ => false) d)
    (hw.key hp.snd.num (d:=fun _ => false) d)

theorem equation_can (he : Can M c (fun i => eqn (e i)))
    (hx : Can M c (fun i => bits (x i))) (hw : Can M c (fun i => bits (w i))) :
    Can M c (fun i => W.bit ((e i).holds (read (x i) (w i)))) := by
  have l := read_can (p:=fun i => (e i).left) he.fst hx hw
  have r := read_can (p:=fun i => (e i).right) he.snd.fst hx hw
  have out := read_can (p:=fun i => (e i).output) he.snd.snd hx hw
  apply (out.eq (l.both r).neg).congr
  intro i
  unfold Equation.holds nand
  cases read (x i) (w i) (e i).output <;>
    cases read (x i) (w i) (e i).left <;> cases read (x i) (w i) (e i).right <;> rfl

/-- Direct Boolean evaluation. Collect the equations that fail, test the
    resulting array for emptiness, and inspect the indicated output bit. -/
theorem sat_can (h : Can M c (fun i => fm (A i)))
    (hx : Can M c (fun i => bits (x i))) (hw : Can M c (fun i => bits (w i))) :
    Can M c (fun i => W.bit ((A i).sat (x i) (w i))) := by
  let es := fun i => (A i).eqs
  have a : Can M c (fun i => codeList eqn (es i)) := h.fst
  have test := equation_can (e:=fun i : Item es => i.a) (Can.item M c es eqn)
    (hx.lift es eqn) (hw.lift es eqn)
  have fails := a.keep (fun i y => !y.holds (read (x i) (w i))) test.neg
  have all : Can M c (fun i =>
      W.bit ((A i).eqs.all fun g => g.holds (read (x i) (w i)))) := by
    apply (fails.len.eq (Can.nat M c 0)).congr
    intro i
    apply congrArg W.bit
    apply Bool.eq_iff_iff.mpr
    simp [List.filter_eq_nil_iff, es]
  exact all.both (read_can (p:=fun i => (A i).output) h.snd hx hw)

/-- Concatenate the code and the three length-delimited fields. The only
    extra size hypothesis is for the externally supplied unary length k. -/
theorem input_can (ha : Can M c (fun i => bits (A i).code))
    (hx : Can M c (fun i => bits (x i))) (hv : Can M c (fun i => bits (v i)))
    (hk : Can M c (fun i => W.nat (k i))) (bk : Bound M c k) :
    Can M c (fun i => bits ((A i).input (x i) (v i) (k i))) :=
  ((((ha.append (hx.len.unary hx.length)).append hx).append
    (hv.len.unary hv.length)).append hv).append (hk.unary bk)

def select (r : Bits) (t : List Bits) : Bits := t[Prime.row r.length]?.getD []

noncomputable def tag (r w : Bits) : Bits := word false r.length [] (r ++ w)

theorem row_can (hr : Can M c (fun i => bits (v i))) :
    Can M c (fun i => W.nat (Prime.row (v i).length)) := by
  apply (hr.len.row hr.length).congr
  intro i
  exact congrArg W.nat (Prime.Search.query _).2.1

theorem select_can (hr : Can M c (fun i => bits (v i)))
    (ht : Can M c (fun i => codeList bits (t i))) :
    Can M c (fun i => bits (select (v i) (t i))) :=
  ht.key (row_can hr) (d:=fun _ => []) (Can.const M c (bits []))

theorem tag_can (hr : Can M c (fun i => bits (v i)))
    (hw : Can M c (fun i => bits (w i))) :
    Can M c (fun i => bits (tag (v i) (w i))) := by
  have header : Can M c (fun i => bits (false :: unary (v i).length)) :=
    (Can.const M c (.bit false)).pair (hr.len.unary hr.length)
  apply (header.append (hr.append hw)).congr
  intro i
  simp only [tag,word,List.append_nil,bits]

theorem tag_length (r w : Bits) : (tag r w).length = 2*r.length + 2 + w.length := by
  rw [tag,Sampling.Flexible.Tagged.length,Sampling.Flexible.Tagged.span,
    List.length_nil,List.length_append]
  omega

#print axioms sat_can
#print axioms input_can
#print axioms select_can
#print axioms tag_can

end SharpFlow.Advice.Eliminate.Wiring.Padding.SAT

