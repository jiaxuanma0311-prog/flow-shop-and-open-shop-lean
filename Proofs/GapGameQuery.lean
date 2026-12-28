import GapGameTerminal
import EliminateReduction

namespace SharpFlow.Advice.Eliminate
open Classical
noncomputable section

namespace QueryGates
open FlowShop.Game.Projection (Bundle)
variable (F : Formula) (x v : Bits) (k : ℕ)

abbrev Index (F : Formula) (k : ℕ) := Fin (k+1) ⊕ Bool ⊕ Fin F.eqs.length

def literal (b : Bool) : Index F k := .inr (.inl b)
def gate (i : Fin F.eqs.length) : Index F k := .inr (.inr i)

def wire : Port → Index F k
  | .lit b => literal F k b
  | .key i => literal F k (atBit x i)
  | .bit i =>
    if i < v.length then literal F k (atBit v i)
    else if h : i-v.length < k then .inl (Fin.castSucc ⟨i-v.length,h⟩)
    else literal F k false

def values (z : Fin (k+1) → Bool) : Port → Bool :=
  read x (v ++ List.ofFn (fun i : Fin k => z i.castSucc))

def place (z : Fin (k+1) → Bool) : Index F k → Bool
  | .inl i => z i
  | .inr (.inl b) => b
  | .inr (.inr i) =>
    values x v k z (F.eqs.get i).left && values x v k z (F.eqs.get i).right

theorem place_wire (z : Fin (k+1) → Bool) (p : Port) :
    place F x v k z (wire F x v k p) = values x v k z p := by
  cases p with
  | lit | key => rfl
  | bit i =>
    by_cases h : i < v.length
    · simp only [wire,if_pos h,values,read,atBit,List.getElem?_append_left h]
      rfl
    simp only [wire,if_neg h,values,read,atBit,
      List.getElem?_append_right (le_of_not_gt h)]
    by_cases e : i-v.length < k
    · rw [dif_pos e,List.getElem?_eq_getElem (by simpa using e),List.getElem_ofFn]
      rfl
    · rw [dif_neg e,List.getElem?_eq_none (by simpa using le_of_not_gt e)]
      rfl

def net : FlowShop.Game.Projection.Net (Index F k) where
  band p q w := ∃ i, p = wire F x v k (F.eqs.get i).left ∧
    q = wire F x v k (F.eqs.get i).right ∧ w = gate F k i
  bnot w r := ∃ i, w = gate F k i ∧ r = wire F x v k (F.eqs.get i).output
  copy _ _ := False
  one p := p = literal F k true
  zero p := p = literal F k false

theorem complete (z : Fin (k+1) → Bool) (hz : predicate F x v k z = true) :
    (net F x v k).Accept (wire F x v k F.output) (place F x v k z) := by
  simp only [predicate,Formula.sat,Bool.and_eq_true,List.all_eq_true,Equation.holds,
    beq_iff_eq] at hz
  refine ⟨?_,?_,?_,fun _ _ h => h.elim,?_,?_⟩
  · rw [place_wire]
    exact hz.2
  · rintro _ _ _ ⟨i,rfl,rfl,rfl⟩
    rw [place_wire,place_wire]
    rfl
  · rintro _ _ ⟨i,rfl,rfl⟩
    rw [place_wire]
    exact hz.1 _ (List.get_mem F.eqs i)
  · rintro _ rfl; rfl
  · rintro _ rfl; rfl

theorem decode (z : Index F k → Bool)
    (hz : (net F x v k).Accept (wire F x v k F.output) z) :
    predicate F x v k (fun i => z (.inl i)) = true := by
  let a : Fin (k+1) → Bool := fun i => z (.inl i)
  have lit (b) : z (literal F k b) = b := by
    cases b
    · exact hz.zero _ rfl
    · exact hz.one _ rfl
  have val (p : Port) : z (wire F x v k p) = values x v k a p := by
    rw [←place_wire F x v k a p]
    cases p with
    | lit | key => exact lit _
    | bit i =>
      rw [wire]
      split
      · exact lit _
      split
      · rfl
      · exact lit _
  simp only [predicate,Formula.sat,Bool.and_eq_true,List.all_eq_true,Equation.holds,beq_iff_eq]
  refine ⟨?_,(val _).symm.trans hz.ok⟩
  intro g hg
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
  change values x v k a _ = nand (values x v k a _) (values x v k a _)
  rw [← val,← val,← val,hz.bnot _ _ ⟨i,rfl,rfl⟩,hz.band _ _ _ ⟨i,rfl,rfl,rfl⟩]
  rfl

/-- All the original inputs are visible, including the dummy variable.
    A gate equation pins its output indirectly by negating the AND bit.
    There is no acyclicity hypothesis on the equations. -/
def presentation : (FlowShop.Game.Projection.initial (predicate F x v k)).Presentation
    (Index F k) Unit where
  defaultLabel := ⟨fun _ => false⟩
  net _ := net F x v k
  o := wire F x v k F.output
  wires e _ := .inl e
  bits := ⟨fun b _ => b,fun _ _ h => congrFun h ()⟩
  relation _ t := by
    constructor
    · rintro ⟨z,h,out⟩
      exact ⟨fun i => z (.inl i),decode F x v k z h, fun i hi => out i hi⟩
    · rintro ⟨z,h,out⟩
      exact ⟨place F x v k z,complete F x v k z h,fun i hi => out i hi⟩

theorem bit_count : Fintype.card (Index F k) ≤ (F.input x v k).length := by
  simp only [Index,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,Formula.input,
    Formula.code,List.length_append,unary_length]
  omega

/-- The exact initial condition of Sources.boolean, uniformly in the
    constants, prefix, number of unassigned bits and encoded query size. -/
theorem init {a : ℕ} (ha : 10 ≤ a)
    (F : Formula) (x v : Bits) (k l : ℕ) (len : (F.input x v k).length ≤ l) :
    Bundle.HasNet a (Bundle.base (predicate F x v k)) l := by
  have size := (bit_count F x v k).trans len
  have pos : 0 < Fintype.card (Index F k) := Fintype.card_pos
  have bound : l ≤ l^(32*a) := Nat.le_self_pow (by omega) _
  refine ⟨{ I := Index F k, J := Unit, net := presentation F x v k,
            tape := (size.trans bound).trans (Nat.le_self_pow (by decide) _),
            index := ?_ }⟩
  rw [Fintype.card_unit]
  exact pos.trans_le (size.trans bound)

#print axioms init
#print axioms complete
#print axioms decode
end QueryGates
end
end SharpFlow.Advice.Eliminate
