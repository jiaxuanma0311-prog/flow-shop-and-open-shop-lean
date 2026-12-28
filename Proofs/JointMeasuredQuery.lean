import JointPriced
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.CurrentPaths SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option maxRecDepth 4200
set_option exponentiation.threshold 6000

def workLimit (H : Provider) (h z q : ℕ) :=
  let r := Compact.exponent h z (seedFactor depth alphabet)
  (q+2)^(2*2641) + (q+2)^listDegree H +
    ((q+2)^(4*(30+15*(r+4))) + (q+2)^(1+power H (4*r+13)))

theorem limit_small (H : Provider) (h z : ℕ) : CheckWork.Small (workLimit H h z) :=
  ((CheckWork.Small.par.pow (2*2641)).add (CheckWork.Small.par.pow (listDegree H))).add
    ((CheckWork.Small.par.pow _).add (CheckWork.Small.par.pow _))

variable {i k a h z d L : ℕ} {F : Formula} {x v w : Bits}
    {A : Algorithm} {j : Scale} [Fact (i+2).Prime]
    (g : Compact F x v k (i+1) a h z)
    (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
    [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
    [DecidableEq (Fin (4*z) → g.M.Y)] [DecidableEq (Fin (4*z) → g.M.E)]
    (o : MatrixWork.Order g.game (g.enc p legal) (PathWork.ID 26 (i+2)))

theorem matrix (H : Provider) (prime : i = Prime.row (F.input x v k).length)
    (fit : Fits 501 100 d) (big : 240*depth ≤ i+2) (size : Joint.Orders.threshold 26 ≤ i+2)
    (good : ValidTable format CheckWork.run i w) (large : 512 ≤ i+2) (threshold : L ≤ i+2)
    (quality : Guarantees A j L 1 (Closing.factor h z d)) :
    let s := o.build H (loaded H good big)
    let r := Compact.exponent h z (seedFactor depth alphabet)
    (s.data.query s.describes.valid 1 d A = true ↔
      ∃ y : Bits, y.length = k ∧ F.sat x (v++y) = true) ∧
    s.choices.count ≤ 2^((r+4)*(i+2)) ∧
    price H i w + (s.fee + o.graphs H) ≤ workLimit H h z (F.input x v k).length := by
  intro s r
  have eq : i+1+1 = Prime.row (F.input x v k).length+2 := by omega
  obtain ⟨bit,count,_,b⟩ := MatrixWork.uniform (cutoff:=0) g p legal o H (loaded H good big)
    (cardinal i) eq large threshold (by decide : 0 < 1) (by have := fit.1; omega)
    (loaded_ok H good fit big size) quality
  exact ⟨bit.correct,count,Nat.add_le_add (price_le H w prime) b⟩

end
end SharpFlow.Advice.Eliminate.Wiring
