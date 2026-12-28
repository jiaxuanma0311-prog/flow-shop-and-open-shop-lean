import SearchPolyWire
import SearchPolyCNF
import SearchPolyDAGScan

namespace SharpFlow.Advice.Eliminate.SearchPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers
set_option maxHeartbeats 800000
set_option maxRecDepth 3500

namespace Conversion

/-- Preserve key positions. Input bits beyond the specified free width
are replaced by false as in Net.lower. Gate j is bound to bit n+j. -/
def source (n : ℕ) : Ref → Port
  | .inl p => cap n p
  | .inr j => .bit (n+j)

def record (n k : ℕ) (p : Ref × Ref) : Equation :=
  ⟨source n p.1,source n p.2,.bit (n+k)⟩

def empty : Ref × Ref := (.inl (.lit false),.inl (.lit false))

def equations (n i : ℕ) (ps : List (Ref × Ref)) :=
  (List.range ps.length).map (fun j => record n (i+j) (ps[j]?.getD empty))

theorem cons (n i : ℕ) (p : Ref × Ref) (ps : List (Ref × Ref)) :
    equations n i (p::ps) = record n i p :: equations n (i+1) ps := by
  simp only [equations,List.length_cons,ReadDAG.range_first,List.map_cons,List.map_map,
    Function.comp_def,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Nat.add_zero,Nat.succ_add,Nat.add_succ]

theorem lower {α : Type} (g : Net α) (f : α → Ref) (n i : ℕ) :
    g.lower (source n ∘ f) (n+i) =
      ⟨equations n i (dump g f i).1,source n (dump g f i).2⟩ := by
  induction g generalizing i with
  | ret => rfl
  | gate a b t ih =>
    have r : push (.bit (n+i)) (source n ∘ f) = source n ∘ push (.inr i) f := by
      funext p
      cases p <;> rfl
    rw [Net.lower,r,Nat.add_assoc,ih]
    simp only [dump,cons,record,Function.comp_apply]

theorem encode_eq (g : Net Port) (n : ℕ) :
    Eliminate.encode g n =
      ⟨equations n 0 (flat g).1,source n (flat g).2⟩ :=
  lower g Sum.inl n 0

universe u
variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}
  {n j : X → ℕ} {r : X → Ref} {p : X → Ref × Ref} {ps : X → List (Ref × Ref)}

theorem source_can (hn : Can M c (fun x => W.nat (n x))) (h : Can M c (fun x => ref (r x))) :
    Can M c (fun x => port (source (n x) (r x))) := by
  apply h.caseRef (f:=fun x a => port (source (n x) a))
  · intro p hp
    have u := hp.snd.num
    apply hp.portCase (f:=fun x a => port (cap (n x) a)) hp.snd.ok.lit u.keyPort
    apply ((u.lt hn).branch u.bitPort (Can.const M c (port (.lit false)))).congr
    intro x
    simp only [portNum,cap,decide_eq_true_eq,apply_ite port]
  · exact fun _ q => (hn.add q).bitPort

theorem record_can (hn : Can M c (fun x => W.nat (n x))) (hj : Can M c (fun x => W.nat (j x)))
    (h : Can M c (fun x => node (p x))) :
    Can M c (fun x => eqn (record (n x) (j x) (p x))) :=
  (source_can (r:=fun x => (p x).1) hn h.fst).pair
    ((source_can (r:=fun x => (p x).2) hn h.snd).pair (hn.add hj).bitPort)

theorem rows_can (hn : Can M c (fun x => W.nat (n x)))
    (h : Can M c (fun x => codeList node (ps x))) :
    Can M c (fun x => codeList eqn (equations (n x) 0 (ps x))) := by
  let js := fun x => List.range (ps x).length
  have j := Can.item M c js W.nat
  have a := (h.lift js W.nat).key j (d:=fun _ => empty) (Can.const _ _ (node empty))
  have recs := record_can (hn.lift js W.nat) j a
  simp only [equations,Nat.zero_add]
  exact (h.len.range h.length).map eqn (fun x k => record (n x) k ((ps x)[k]?.getD empty)) recs

end Conversion

universe u
variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}

theorem Can.encode {g : X → Net Port} {n : X → ℕ}
    (h : Can M c (fun x => flatCode (flat (g x)))) (hn : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => fm (Eliminate.encode (g x) (n x))) := by
  simp only [Conversion.encode_eq]
  exact (Conversion.rows_can (ps:=fun x => (flat (g x)).1) hn h.fst).pair
    (Conversion.source_can (r:=fun x => (flat (g x)).2) hn h.snd)

#print axioms Can.encode
end SharpFlow.Advice.Eliminate.SearchPoly
