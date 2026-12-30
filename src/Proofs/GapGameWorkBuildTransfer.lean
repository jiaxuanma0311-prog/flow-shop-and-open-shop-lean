import GapGameWorkBuildRows
import GapGameWorkBuildQuery
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000

def Mask.cast {l d : ℕ} {S J K U : Type} {input output : U ↪ (Fin (d+1) → Bool)}
    {code target : S ↪ (K → Bool)} {g : (J → U) → Option S} (h : input = output)
    (e : target = code) (B : Raw.Gate l output code g) (m : Mask B.net) :
    Mask (retarget e (adapt h B)).net := by
  subst input target
  exact m

variable {M : Bundle} {u a A C k : ℕ} {s : State M (u^8) a}
    [DecidableEq M.X] [DecidableEq M.E] [DecidableEq s.P.I]
    [DecidableEq M.S] [DecidableEq s.P.J]
    (b : Data s) (D : Decoder (length (u^8) a) (u^8) A C k (M.S × Bool))
    (key : Key D.D D.number) (ht : 16 ≤ u^8) (ha : 225 ≤ a)

/-- The external contribution consists only of the local gates
    produced by the decoder, before either transducer is applied. -/
abbrev RawMask :=
  ∀ x i ρ, Mask ((b.run D ht ha x).1.2 i ρ).net

def Data.chipMask (m : RawMask b D ht ha) (x : M.X)
    (i : s.P.Position x) (ρ : D.D.R) : Mask (b.chip D ht ha key x i ρ).extend :=
  letI := D.eqJ
  let V := (Index.fin (Fintype.card D.D.S)).via D.number.symm
  let B := retarget b.coding (adapt key.canonical ((b.run D ht ha x).1.2 i ρ))
  let W := convert (b.letters.prod Index.bool) s.J.opt s.P.augmented B
  let B₀ : Mask B.net := Mask.cast key.canonical b.coding _ (m x i ρ)
  let m₁ := Mask.converted (b.letters.prod Index.bool) s.J.opt s.P.augmented B B₀
  let m₂ := Mask.protectedNet D.query V W key.good m₁
  Mask.extend (protect D.query V W key.good) m₂

variable (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (hu : 16 ≤ u) (dim : degree (length (u^8) a) A + 4 ≤ u^4)

def Data.roundMasks (m : RawMask b D (hu.trans (Nat.le_self_pow (by decide) _)) ha) :
    let q := b.round D key H ha hu dim
    ∀ e s, Mask (q.gates.localCheck.net e s) :=
  fun e seed => b.chipMask D key (hu.trans (Nat.le_self_pow (by decide) _)) ha m
    (M.game.left e) (⟨e,rfl⟩,seed.1) seed.2

#print axioms Data.roundMasks
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
