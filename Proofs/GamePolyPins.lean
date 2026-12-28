import GamePolyOffset
import GamePolyBoundTape
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence
namespace Next
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 12000

variable {L : Class} {m : Native L} {H : SharpFlow.Tests.Ports.Numbered.Provider}

def pinW (H : SharpFlow.Tests.Ports.Numbered.Provider) (a A : ℕ) (w e z : W) : W :=
  let r := rotated H w e
  let q := (fieldIds w).list.length
  let d := (proofCols a A w).list.length
  let p := (address w r.snd.fst).num
  let k := e.snd.fst.num
  W.nat ((oldPins w).list.length + (p*(cellW a A w).list.length +
    ((layoutW a A w).list.length +
      (r.fst.num * (q*((d+1)*q)) + (k*((d+1)*q) + (d*q+z.num))) + 1)) + 1)

theorem pinW_poly (ops : CheckOps m) (ports : PortPoly.Routine m H) (a A : ℕ)
    {x y t : W → W} (w : m.poly x) (e : m.poly y) (z : m.poly t) :
    m.poly (fun s => pinW H a A (x s) (y s) (t s)) := by
  have r := rotated_poly ops ports w e
  have q := m.len (m.compose w (field_poly ops))
  have d := m.len (m.compose w (cols_poly ops a A))
  have p := address_poly w (m.left (m.right r))
  have k := m.left (m.right e)
  have o := m.const (.nat 1)
  have v := m.mul (m.add d o) q
  have g := m.add (m.mul (m.left r) (m.mul q v)) (m.add (m.mul k v) (m.add (m.mul d q) z))
  have i := m.add (m.add (m.len (m.compose w (layout_poly ops a A))) g) o
  have t₀ := m.add (m.add (m.len (m.compose w (oldPins_poly m)))
    (m.add (m.mul p (m.len (m.compose w (cell_poly ops a A)))) i)) o
  simp only [W.num] at t₀
  exact t₀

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


theorem pinW_ok (e : Arc s d₀) (z : ZMod P₀) :
    letI := (s₁).eqI
    pinW H a p.A w₀ (edgeName s (E:=E) ok large e) (rankQ large z) =
      .nat ((s₁).state.I.rank ((s₁).state.P.net.wires e z)).val := by
  letI := s.eqJ
  letI := s.eqY
  letI := s.eqE
  letI := (d₀).eqJ
  let r := original s (E:=E) ok large H e
  let i := Work.Index.layout (Batch.guardedLength s.state.P d₀) d₁ (d₀).query s.state.J
  let c := ((s.state.order.address old).code r.2.1)
  have k := offset (q₀).r (d₀).query i s.state.J c r.1 e.2.1 z
  have ad : address w₀ (addrRow s d₀ r).snd.fst = .nat c.val :=
    address_ok s Q ok large old lbl r.2.1
  unfold pinW
  rw [rotation_ok,cols_ok,fieldLen,oldPins_ok,cell_ok s Q ok large H lbl,layout_ok]
  dsimp only
  rw [ad]
  exact congrArg W.nat k.symm

end Next

end SharpFlow.Advice.Eliminate.GamePoly
