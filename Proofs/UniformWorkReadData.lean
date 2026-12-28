import CurrentCostOpenNative
import GapGameTrackParse

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open Closing.Codec Closing.Codec.Reader

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-- The linear-size special case of Cobham bounded recursion on notation.
See P. Clote, Computation Models and Function Algebras, §3.2, Def. 3.18
and Thm. 3.19, https://bioinformatics.bc.edu/clotelab/pub/cloteHandbookRecTheory.pdf#page=27.
Read a binary string with a leading sentinel (so leading zeros are retained).
The two successor routines are fixed specializations of g on the last bit.
A self-delimiting prefix encoding of W has length O(mass), including tags
and doubled digits for naturals. The bound therefore supplies a linear
bit-length bound for *every* prefix. A padded binary word of this length
bounds the numerical code. Taking the list spine and the bit flags is a
linear scan. This rule is only invoked after both obligations are proved. -/
structure ReaderOps {D : Class} (m : Native D) : Prop where
  fold : ∀ (g : W → W) (c : W) (a : ℕ), m.poly g →
    (∀ xs : List Bool,
      (xs.foldl (fun w b => g (.pair w (.bit b))) c).mass ≤ a * (xs.length + 1)) →
    m.poly (fun s => (s.list.map W.ok).foldl (fun w b => g (.pair w (.bit b))) c)

def encPort : Port → W
  | .lit b => .pair (.nat 0) (.bit b)
  | .key n => .pair (.nat 1) (.nat n)
  | .bit n => .pair (.nat 2) (.nat n)

def encEquation (e : Equation) : W :=
  .pair (encPort e.left) (.pair (encPort e.right) (encPort e.output))

def encFormula (f : Formula) : W :=
  .pair (seq (f.eqs.map encEquation)) (encPort f.output)

def encData (t : Data) : W :=
  .pair (bits t.w) (.pair (encFormula t.F) (.pair (bits t.x) (.pair (bits t.v) (.nat t.k))))

theorem encData_advice (t : Data) : (encData t).fst = bits t.w := rfl

theorem encData_ne (t : Data) : encData t ≠ W.nil := by
  unfold encData
  exact W.noConfusion

private theorem seq_map_inj {α : Type} {f : α → W} (h : Function.Injective f) :
    Function.Injective (codeList f) := by
  intro x y e
  have t := congrArg W.list e
  simp only [codeList_read] at t
  exact List.map_injective_iff.mpr h t

theorem encPort_inj : Function.Injective encPort := by
  intro a b
  cases a <;> cases b <;> simp [encPort]

theorem encEquation_inj : Function.Injective encEquation := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  simp [encEquation,encPort_inj.eq_iff]

theorem encFormula_inj : Function.Injective encFormula := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  change W.pair (codeList encEquation a) (encPort b) =
    W.pair (codeList encEquation c) (encPort d) → _
  simp [(seq_map_inj encEquation_inj).eq_iff,encPort_inj.eq_iff]

theorem encData_inj : Function.Injective encData := by
  have ib : Function.Injective bits := seq_map_inj (@W.bit.inj)
  rintro ⟨a,b,c,d,e⟩ ⟨v,w,x,y,z⟩
  simp [encData,ib.eq_iff,encFormula_inj.eq_iff]
  tauto

end SharpFlow.Advice.Eliminate.UniformWork
