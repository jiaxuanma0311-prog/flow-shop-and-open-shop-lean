import PadCollapse

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

variable {NP : Class} {M : Rules m}

/-- All fields have general machine-theoretic types. No scheduling
    construction, advice algorithm or SAT search appears in them. -/
structure Conventions (M : Rules m) (NP : Class) : Prop where
  operations : CheckOps m
  measure : m.poly (fun x => W.nat x.mass)
  output : Growth m
  alphabets : Nonempty (Encodings M NP)
  call : TimedCall M
  meyer : Translation M

theorem final_search (std : Conventions M NP) (hard : ThreeSAT m.standard NP)
    {f : Bits → Bool} (compute : Computes m f) (spec : covers f) :
    ∃ p, m.poly p ∧ ∀ xs, (p (formula xs)).ok = true ↔ SAT xs := by
  obtain ⟨E⟩ := std.alphabets
  have ops := std.operations
  have qp := first_search E hard std.output ops std.measure compute spec
  obtain ⟨t,pt,good⟩ := find_table std.call ops std.meyer qp
  have strings := SAT.strings_of_check ops std.measure
  obtain ⟨word,pw,raw⟩ := SAT.native_word strings
  obtain ⟨last,pl,run⟩ := SAT.single_word strings compute
  refine ⟨_,m.compose (m.pair m.identity (m.compose pw pt)) pl,fun xs => ?_⟩
  obtain ⟨z,gz,ez⟩ := good (word (formula xs))
  rw [raw,bits_length] at gz
  rw [ez,run,W.ok]
  exact SAT.single_correct spec xs z gz

theorem eliminate (std : Conventions M NP) (hard : ThreeSAT m.standard NP)
    (incl : D ⊆ NP) {f : Bits → Bool} (compute : Computes m f) (spec : covers f) :
    D = NP := by
  obtain ⟨p,hp,solve⟩ := final_search std hard compute spec
  apply Set.Subset.antisymm incl
  intro L hl
  obtain ⟨g,hg,red⟩ := hard L hl
  apply m.accepts (m.compose hg hp)
  intro s
  obtain ⟨xs,eq,ok⟩ := red s
  rw [eq,solve,ok]

#print axioms eliminate
end SharpFlow.Advice.Eliminate.Wiring.Padding
