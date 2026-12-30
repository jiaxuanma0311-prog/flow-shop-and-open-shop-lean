import T2.Linear
namespace FinalT2.Linear.Test
open FlowShop.Game
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {K X Y E I J B R S : Type} [Field K]
    (G : Test K X Y E I J B R S) [Fintype J]

def Xrow (i : I) : Row K (Coord I B) := unitRow (some (.inl i))
def Brow (e : E) (i : I) (j : J) : Row K (Coord I B) :=
  unitRow (some (.inr (.inr (i,G.block e j))))
def Rrow (i : I) : Row K (Coord I B) := unitRow (some (.inr (.inl i)))

inductive Equation (e : E) (u : Seed K J) : Row K (Coord I B) → Prop where
  | leading : Equation e u (Xrow G.o - unitRow none)
  | own (f i) : G.left f = G.left e →
      Equation e u (G.Brow f G.o (G.own f i) - Xrow i)
  | projection (f q) : G.left f = G.left e →
      Equation e u (G.Brow f G.o (G.proj q) - Xrow (G.pins f q))
  | bit (f i) : G.left f = G.left e → (G.circuit (G.left e)).bit i →
      Equation e u (G.Brow f i (G.own f i) - Xrow i)
  | band (f i j k) : G.left f = G.left e → (G.circuit (G.left e)).band i j k →
      Equation e u (Xrow k - G.Brow f i (G.own f j))
  | bnot (i j) : (G.circuit (G.left e)).bnot i j →
      Equation e u (Xrow j - (unitRow none - Xrow i))
  | copy (i j) : (G.circuit (G.left e)).copy i j →
      Equation e u (Xrow j - Xrow i)
  | one (i) : (G.circuit (G.left e)).one i → Equation e u (Xrow i - unitRow none)
  | zero (i) : (G.circuit (G.left e)).zero i → Equation e u (Xrow i)
  | test (i) : Equation e u
      (u.1 • Xrow i + (∑ j, u.2 j • G.Brow e i j) + Rrow i)

def space (e : E) (u : Seed K J) := Submodule.span K {r | G.Equation e u r}

variable [Fintype I] [Fintype B] (d : Data I B K)
@[simp] theorem valueX (i : I) : eval d (Xrow i) = tape d i := eval_unit d _
@[simp] theorem valueOne : eval d (unitRow none) = 1 := eval_unit d _
omit [Fintype J] in
@[simp] theorem valueB (e : E) (i : I) (j : J) :
    eval d (G.Brow e i j) = G.row d e i j := eval_unit d _
@[simp] theorem valueR (i : I) : eval d (Rrow i) = rhs d i := eval_unit d _

theorem valueTest (e : E) (u : Seed K J) (i : I) :
    eval d (u.1 • Xrow i + (∑ j, u.2 j • G.Brow e i j) + Rrow i) = 0 ↔
    u.1 * tape d i + dot (G.row d e i) u.2 = -rhs d i := by
  simp only [eval_add,eval_sum,eval_smul,valueX,valueB,valueR,add_eq_zero_iff_eq_neg]
  simp only [dot,mul_comm (u.2 _)]

theorem accepted (e : E) (u : Seed K J) :
    orthogonal d (G.space e u) ↔ G.Accept e u d := by
  rw [space,span_iff]
  constructor
  · intro p
    change ∀ r, G.Equation e u r → eval d r = 0 at p
    refine ⟨⟨?_,?_,?_,?_⟩,fun i => (G.valueTest d e u i).mp (p _ (.test i))⟩
    · simpa only [eval_sub,valueX,valueOne,sub_eq_zero] using p _ .leading
    · intro f hf i
      simpa only [eval_sub,valueB,valueX,sub_eq_zero] using p _ (.own f i hf)
    · intro f hf q
      simpa only [eval_sub,valueB,valueX,sub_eq_zero] using p _ (.projection f q hf)
    · intro f hf
      constructor
      · intro i hi
        simpa only [eval_sub,valueB,valueX,sub_eq_zero] using p _ (.bit f i hf hi)
      · intro i j k h
        simpa only [eval_sub,valueB,valueX,sub_eq_zero] using p _ (.band f i j k hf h)
      · intro i j h
        simpa only [eval_sub,valueX,valueOne,sub_eq_zero] using p _ (.bnot i j h)
      · intro i j h
        simpa only [eval_sub,valueX,sub_eq_zero] using p _ (.copy i j h)
      · intro i h
        simpa only [eval_sub,valueX,valueOne,sub_eq_zero] using p _ (.one i h)
      · intro i h
        simpa only [valueX] using p _ (.zero i h)
  · intro p r hr
    change G.Equation e u r at hr
    have ok := p.1.constraints e rfl
    cases hr with
    | leading => simpa only [eval_sub,valueX,valueOne,sub_eq_zero] using p.1.lead
    | own f i h => simpa only [eval_sub,valueB,valueX,sub_eq_zero] using p.1.selfSlot f h i
    | projection f q h => simpa only [eval_sub,valueB,valueX,sub_eq_zero] using p.1.projection f h q
    | bit f i hf h =>
      simpa only [eval_sub,valueB,valueX,sub_eq_zero] using (p.1.constraints f hf).bit i h
    | band f i j k hf h =>
      simpa only [eval_sub,valueB,valueX,sub_eq_zero] using (p.1.constraints f hf).band i j k h
    | bnot i j h => simpa only [eval_sub,valueX,valueOne,sub_eq_zero] using ok.bnot i j h
    | copy i j h => simpa only [eval_sub,valueX,sub_eq_zero] using ok.copy i j h
    | one i h => simpa only [eval_sub,valueX,valueOne,sub_eq_zero] using ok.one i h
    | zero i h => simpa only [valueX] using ok.zero i h
    | test i => exact (G.valueTest d e u i).mpr (p.2 i)

#print axioms accepted
end
end FinalT2.Linear.Test
