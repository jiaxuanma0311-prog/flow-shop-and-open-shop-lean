import SearchPolyWire

namespace SharpFlow.Advice.Eliminate.SearchPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 600000
set_option maxRecDepth 3200

universe u
variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}

/-- The length budget is needed because the port index is written in unary. -/
theorem Can.portCode {p : X → Port} (h : Can M c (fun x => port (p x)))
    (b : Bound M c (fun x => (p x).code.length)) :
    Can M c (fun x => bits (p x).code) := by
  have idx : Can M c (fun x => W.nat (portNum (p x))) := h.snd.num
  have unaryIndex := idx.unary (b.mono (by
    intro x
    cases p x <;> simp [portNum,port,W.snd,W.num,Port.code] <;> omega))
  apply h.portCase (f:=fun _ q => bits q.code)
  · exact (Can.const M c (.bit false)).pair (h.snd.ok.pair (Can.const M c .nil))
  · exact (Can.const M c (.bit true)).pair ((Can.const M c (.bit false)).pair unaryIndex)
  · exact (Can.const M c (.bit true)).pair ((Can.const M c (.bit true)).pair unaryIndex)

namespace Encoding

def row (e : Equation) := e.left.code ++ e.right.code ++ e.output.code

theorem row_le (F : Formula) (e : Equation) (mem : e ∈ F.eqs) :
    e.left.code.length ≤ F.code.length ∧ e.right.code.length ≤ F.code.length ∧
    e.output.code.length ≤ F.code.length := by
  have t : (row e).length ≤ (F.eqs.flatMap row).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨e,mem,rfl⟩)
  change _ ≤ (unary F.eqs.length ++ F.eqs.flatMap row ++ F.output.code).length ∧
    _ ≤ (unary F.eqs.length ++ F.eqs.flatMap row ++ F.output.code).length ∧
    _ ≤ (unary F.eqs.length ++ F.eqs.flatMap row ++ F.output.code).length
  rw [show row e = e.left.code ++ e.right.code ++ e.output.code by rfl] at t
  simp only [List.length_append] at t ⊢
  omega

end Encoding

/-- Serialize all operands and the final output, including the unary row
count. Each local name fits in the supplied whole-formula length bound. -/
theorem Can.formulaCode {F : X → Formula} (h : Can M c (fun x => fm (F x)))
    (b : Bound M c (fun x => (F x).code.length)) :
    Can M c (fun x => bits (F x).code) := by
  let es := fun x => (F x).eqs
  have rows : Can M c (fun x => codeList eqn (es x)) := h.fst
  have a := Can.item M c es eqn
  have bound := b.lift es eqn
  have le (i : Item es) := Encoding.row_le (F i.x) i.a i.mem
  have l := Can.portCode (p:=fun i => i.a.left) a.fst
    (bound.mono (fun i => (le i).1))
  have r := Can.portCode (p:=fun i => i.a.right) a.snd.fst
    (bound.mono (fun i => (le i).2.1))
  have o := Can.portCode (p:=fun i => i.a.output) a.snd.snd
    (bound.mono (fun i => (le i).2.2))
  have all := rows.map (codeList W.bit) (fun _ => Encoding.row) ((l.append r).append o)
  have endPort := Can.portCode (p:=fun x => (F x).output) h.snd (b.mono (by
    intro x
    simp only [Formula.code,List.length_append]
    omega))
  have result := ((rows.len.unary rows.length).append all.flatten).append endPort
  simpa only [Formula.code,es,Encoding.row,List.flatMap_def,bits] using result

#print axioms Can.formulaCode
end SharpFlow.Advice.Eliminate.SearchPoly

