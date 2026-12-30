import TailParamsArray
import PadCollapse

namespace SharpFlow.Advice.Eliminate.Wiring.Threshold
open FlowShop Closing SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5200

variable {D : Class} {M : Native D}

namespace ArrayPlan

open Quote.Rational

private theorem list_size {α : Type} (a : List α) (f : α → W) :
    (seq (a.map f)).mass = a.length + 1 + (a.map (fun x => (f x).mass)).sum := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,seq,W.mass,List.length_cons,List.sum_cons,ih]
    omega

private theorem array_size {α : Type} (a : Array α) (f : α → W) :
    (seq (a.toList.map f)).mass = a.size + 1 + ∑ i : Fin a.size, (f a[i]).mass := by
  have ha : a.toList = List.ofFn (fun i : Fin a.size => a[i]) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [list_size,Array.length_toList,ha,List.map_ofFn,List.sum_ofFn]
  rfl

theorem encoded_mass (a : Quote.Dense) : (encDense a).mass ≤ inputBits a := by
  rw [encDense,array_size,inputBits]
  apply Nat.add_le_add_left
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [encQuoteRow,array_size,rowBits]
  apply Nat.add_le_add_left
  refine Finset.sum_le_sum (fun j _ => ?_)
  simp only [W.mass,width]
  omega

/-- Accounting for serializing an already computed rational pair. The
    complexity of obtaining the pair is certified separately by M.poly. -/
def emit (x : W) := W.pair (.nat x.fst.num) (.nat x.snd.num)

def written (x : W) : Answer := ⟨x.fst.num,x.snd.num,(emit x).mass⟩

theorem serial_size (x : W) : (written x).bits ≤ (written x).elapsed := by
  simp only [written,Answer.bits,emit,W.mass,width]
  omega

theorem emit_poly (M : Native D) : M.poly emit := by
  have nat (g : W → W) (hg : M.poly g) : M.poly (fun s => .nat (g s).num) :=
    M.add hg (M.const (.nat 0))
  exact M.pair (nat _ (M.left M.identity)) (nat _ (M.right M.identity))

def measure (g : W → W) (a : Quote.Dense) : Answer := written (g (encDense a))

theorem native (growth : Padding.Growth M) {g : W → W} (alg : M.poly g) :
    RationalProgram M (measure g) ∧ ∃ C e, OutputBound (measure g) C e := by
  have hp := M.compose alg (emit_poly M)
  obtain ⟨k,h⟩ := growth _ hp
  refine ⟨⟨_,hp,fun _ _ _ _ _ _ _ => rfl⟩,2^k,k,?_⟩
  intro a _ _ _ _ _ _
  have large : (encDense a).mass+2 ≤ 2*(inputBits a+1) := by have := encoded_mass a; omega
  have up : (measure g a).elapsed ≤ 2^k*(inputBits a+1)^k := by
    rw [←mul_pow]
    exact (h (encDense a)).trans (Nat.pow_le_pow_left large k)
  exact ⟨up,(serial_size _).trans up⟩

end ArrayPlan
end
end SharpFlow.Advice.Eliminate.Wiring.Threshold
