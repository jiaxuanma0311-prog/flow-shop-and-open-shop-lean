import T2.Direct
import T2.RawProgram
import T2.LinearRepeat
namespace FinalT2.Paper
open SharpFlow FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold Closing
open FlowShop.Game.Projection.Bundle.Apply
open SharpFlow.Tests.Ports.Numbered Literature
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 12000
set_option exponentiation.threshold 1200

variable {D NP : Class} {M : Native D} {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {p : Parameters} {E : Work.Provider p} {Q : Work.Build.Tables E} {d L : ℕ}

def encoded (H : SharpFlow.Tests.Ports.Numbered.Provider) (P : ℕ) (hp : 2 ≤ P) : W :=
  Flexible.pathWord (2^Path.seedBits P) (2^Path.depth P) (Export.table H P hp)

/-- The semantic assertion about the actual path generator. -/
def Occupancy (H : SharpFlow.Tests.Ports.Numbered.Provider) (d L : ℕ) :=
  ∀ P (hp : 2 ≤ P), L ≤ P → ∀ a : Fin (P+1), 0 < a.val →
    Window.PathBound (Path.path P hp (Export.port H) a) 1 d (2^Path.depth P) P

/-- The only input is the padded formula. Its length determines the prime. -/
def Writes (M : Native D) (H : SharpFlow.Tests.Ports.Numbered.Provider) (L : ℕ) :=
  ∃ f, M.poly f ∧ ∀ x : Bits, let i := Prime.row x.length
    L ≤ i+2 → f (bits x) = encoded H (i+2) (by omega)

def cutoff (L : ℕ) := max L (2^(1000*Path.denominator))

theorem large {P : ℕ} (_hp : 2 ≤ P) (h : cutoff L ≤ P) : Path.Large P := by
  have t : 2^(1000*Path.denominator) ≤ P := le_trans (le_max_right _ _) h
  have k : 1000*Path.denominator ≤ P.log2 := by
    exact Nat.le_of_not_gt (fun bad => (Nat.not_lt_of_le t)
      (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) bad)))
  exact (Nat.le_div_iff_mul_le (by decide : 0 < Path.denominator)).mpr k

theorem pathProgram (out : Writes M H L) (occ : Occupancy H d L) :
    Direct.PathProgram M d (cutoff L) Export.seedConstant := by
  obtain ⟨f,hf,build⟩ := out
  refine ⟨f,hf,?_⟩
  intro x i h
  have hp : 2 ≤ i+2 := by omega
  have hi : L ≤ i+2 := le_trans (le_max_left _ _) h
  refine ⟨_,Export.family H (i+2) hp,Export.table H (i+2) hp,build x hi,
    Export.realizes H (i+2) hp,by positivity,Export.seeds _ (large hp h),?_⟩
  intro e he
  exact occ _ hp hi (Export.level (i+2) e) (Nat.sub_pos_of_lt he)

theorem tabulated (ops : CheckOps M) (one : Export.OnePath M H L) :
    Writes M H (cutoff L) := by
  obtain ⟨f,hf,run⟩ := one
  refine ⟨_,M.pair (Export.enum_cost ops)
    (M.pair (Export.positions_cost ops) (Export.runAll_cost ops hf)),?_⟩
  intro x i h
  have hp : 2 ≤ i+2 := by omega
  have he := Export.enum_exact (large hp h)
  have hq : Export.prime (bits x) = i+2 := by rw [Export.prime,bits_length]
  have output := Export.runAll_ok (Export.family H (i+2) hp) (bits x) f hq he
    (fun e z => by rw [Export.paths_eq]; exact run x (le_trans (le_max_left _ _) h) e z)
  rw [hq,he,output]
  rfl

theorem threshold (ops : CheckOps M) (measure : M.poly (fun x => W.nat x.mass))
    (source : ThreeSAT M.standard NP) (incl : D ⊆ NP) (sep : D ≠ NP)
    (ports : PortPoly.Routine M H) (dec : GamePoly.Decode.Canonical M Q)
    (ds : DS14) (hd : 0 < d) (prog : Export.RawProgram M H L) (occ : Occupancy H d L) :
    Explicit M :=
  Direct.conditional ops measure source incl sep ports dec ds hd
    (pathProgram (tabulated ops (Export.onePath ops prog)) (fun P hp h => occ P hp (le_trans (le_max_left _ _) h)))

#print axioms threshold
end
end FinalT2.Paper
