import GamePolyMachine
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Next
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 12000

def context (w seed e : W) := W.pair w.snd (.pair e seed)
def frame (a A : ℕ) (w : W) :=
  Stepper.pkt (inserted w) (fieldIds w) (proofCols a A w) (layoutW a A w)

def checked (a A : ℕ) (g : W → W) (x : W) :=
  let w := x.fst.fst
  Stepper.machine (frame a A w) (g x)

variable {L : Class} {m : Native L}
theorem checked_poly (ops : CheckOps m) (a A : ℕ) {g : W → W} (hg : m.poly g) :
    m.poly (checked a A g) := by
  have w := m.left (m.left m.identity)
  have h : m.poly (frame a A) := m.pair (inserted_poly m)
    (m.pair (field_poly ops) (m.pair (cols_poly ops a A) (layout_poly ops a A)))
  exact Stepper.machine_poly ops (m.compose w h) hg

variable {M : Bundle} {u a : ℕ} (s : Source M (u^8) a)
    {p : Parameters} {E : Work.Provider p} (Q : Tables E)
    (ok : p.Fits a) (large : minimum p a ≤ u)
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (old : M.game.LocalSizes (u^8) a)
    (lbl : (decoder s (E:=E) ok large).D.Z ↪ W)
local notation "d₀" => decoder s (E:=E) ok large
local notation "v₀" => Q.scale ok large s.state.P
local notation "s₁" => Build.Update.source (s.step H Q ok large old)
local notation "w₀" => prepared s Q ok large lbl
local notation "P₀" => Trial.candidate (u^8)
local notation "d₁" => Bundle.Apply.degree (Bundle.Apply.length (u^8) a) p.A
local notation "L₀" => Chip.Layout (Batch.guardedLength s.state.P d₀) (d₀).D.J s.state.P.J d₁
local notation "q₀" => Next.round s Q ok large H

local notation "i₀" => Work.Index.layout (Batch.guardedLength s.state.P d₀) d₁ (d₀).query s.state.J

theorem frame_ok :
    frame a p.A w₀ =
      Stepper.dims (q₀).r (Batch.guardedLength s.state.P d₀) (d₀).query s.state.J := by
  have t : dimensions (w₀).snd = Decode.header d₀ :=
    dims_ok s v₀ lbl _ _
  have i : inserted w₀ = ids (d₀).query.items.length := by rw [inserted,t];rfl
  have l : layoutW a p.A w₀ = ids (i₀).items.length := by
    have q := layout_ok s Q ok large lbl
    rw [Work.Index.size]
    simp only [layoutW,inc,ids_length] at q
    exact congrArg ids q
  have d : proofCols a p.A w₀ = ids (d₁+1) := by
    have q := cols_ok s Q ok large lbl
    simp only [proofCols,column,ids_length] at q
    exact congrArg ids q
  have q : fieldIds w₀ = ids P₀ := by
    change ids (Trial.candidate ((ids u).list.length^8)) = _
    rw [ids_length]
  rw [frame,i,q,d,l]
  rfl

theorem checked_ok (g : W → W) (y : s.state.P.I × (d₀).D.R) (e : M.E)
    (gate : letI := (q₀).eqJ
            letI := s.eqJ
            letI : DecidableEq (q₀).gates.I := inferInstanceAs (DecidableEq L₀)
            Lists ((q₀).gates.localCheck.net e y) (addr i₀)
              (g (.pair (.pair w₀ (seedName s (E:=E) ok large y)) (edgeId s e)))) :
    bodyNet s Q ok large H lbl (checked a p.A g) y e := by
  letI := (q₀).eqJ
  letI := s.eqJ
  let B : Check (q₀).r (Chip.Layout (Batch.guardedLength s.state.P d₀)
      (q₀).r.J s.state.P.J (q₀).r.d) s.state.P.J := (q₀).gates.localCheck
  have t := Stepper.machine_ok (q₀).r (d₀).query s.state.J (available large).1 B
    (fun _ _ _ => rfl) e y gate
  rw [←frame_ok s Q ok large H lbl] at t
  exact t

end Next

end SharpFlow.Advice.Eliminate.GamePoly
