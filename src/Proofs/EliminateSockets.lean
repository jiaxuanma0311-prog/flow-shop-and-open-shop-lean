import EliminateCompare

namespace SharpFlow.Advice.Eliminate.Sampling
open scoped Classical
noncomputable section
open FlowShop.CurrentPaths.Seed.Existence
open Build

namespace Shape
variable {i α : ℕ} (S : Shape i α)

/-- All query pairs accepted by the outer format check arise by
encoding a pair in this type. No search over this type occurs. -/
structure Input where
  letters : S.Addr → S.A
  fields : S.Field → State i × Bool

def valuation (r : S.Input) := read (encodeMap r.letters) (encodeMap r.fields)
def wires := Set.range (fun a : Port => fun r : S.Input => S.valuation r a)

theorem ready : Ready S.wires S.valuation := by
  rintro _ ⟨j,rfl⟩
  exact ⟨j,fun _ => rfl⟩

theorem fixed : Fixed S.wires :=
  fun b => ⟨Port.lit b,rfl⟩

theorem letterBit (a : S.Addr) (b : S.A) :
    Can S.wires 0 (fun r => @decide (r.letters a = b) (Classical.propDecidable _)) := by
  apply free
  refine ⟨Port.key (Fintype.equivFin (S.Addr × S.A) (a,b)).val,?_⟩
  funext r
  apply Bool.eq_iff_iff.mpr
  exact (coord r.letters a b).trans decide_eq_true_iff.symm

theorem fieldBit (a : S.Field) (b : State i × Bool) :
    Can S.wires 0 (fun r => @decide (r.fields a = b) (Classical.propDecidable _)) := by
  apply free
  refine ⟨Port.bit (Fintype.equivFin (S.Field × (State i × Bool)) (a,b)).val,?_⟩
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact coord r.fields a b

def fetchCost (i : ℕ) := 6 + Fintype.card (State i) * 3

theorem stateBit (a : S.Field) (q : State i) :
    Can S.wires (fetchCost i)
      (fun r => @decide ((r.fields a).1 = q) (Classical.propDecidable _)) := by
  have h := existsAll (fun b : Bool => fun r : S.Input => r.fields a = (q,b))
    S.fixed (fun b => S.fieldBit a (q,b))
  apply (h.up (by rw [Fintype.card_bool,fetchCost];omega)).eq
  intro r
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨b,e⟩ => congrArg Prod.fst e,fun e => ⟨(r.fields a).2,Prod.ext e rfl⟩⟩

theorem outBit (a : S.Field) :
    Can S.wires (fetchCost i) (fun r => (r.fields a).2) := by
  have h := existsAll (fun k : State i => fun r : S.Input => r.fields a = (k,true))
    S.fixed (fun k => S.fieldBit a (k,true))
  apply (h.up (by unfold fetchCost;omega)).eq
  intro r
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨k,e⟩ => congrArg Prod.snd e,fun e => ⟨(r.fields a).1,Prod.ext rfl e⟩⟩

def decoded (r : S.Input) : S.Desc :=
  ⟨(r.fields (.inl none)).1, fun q => (r.fields (.inl (some q))).2,
    fun t q a => (r.fields (.inr (t,q,a))).1⟩

def inst : Build.Instance S.Input S.A (Rows (i+2) α) (State i) where
  program := fun r => machine (S.decoded r)
  start := fun r => (S.decoded r).1
  row := fun r j => extend (fun t => r.letters (j,t))

theorem wiring : S.inst.Wired S.wires (fetchCost i) S.W := by
  refine ⟨S.fixed,?_,?_,?_,?_⟩
  · exact fun q => S.stateBit (.inl none) q
  · exact fun q => S.outBit (.inl (some q))
  · intro t ht q a y
    apply (S.stateBit (.inr (⟨t,ht⟩,q,a)) y).eq
    intro r
    apply Bool.eq_iff_iff.mpr
    simp only [inst,decoded,machine,dif_pos ht,decide_eq_true_eq]
  · intro t ht j a
    apply ((S.letterBit (j,⟨t,ht⟩) a).up (Nat.zero_le _)).eq
    intro r
    apply Bool.eq_iff_iff.mpr
    simp only [inst,extend,dif_pos ht,decide_eq_true_eq]


end Shape
end
end SharpFlow.Advice.Eliminate.Sampling
