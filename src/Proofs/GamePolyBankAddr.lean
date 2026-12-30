import GamePolyBank
import GamePolyClose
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
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 12000
variable {L : Class} {m : Native L}

def rowAddr (a A : ℕ) (w e x : W) :=
  W.nat ((oldPins w).list.length +
    ((address w e).num*(cellW a A w).list.length + x.num) + 1)

def useRow (w y e : W) := W.bit (decide (oldY w e = y.snd))
def rowFlag (a A : ℕ) (w e : W) := rowAddr a A w e (.nat 1)

def rowWire (a A : ℕ) (w e j : W) :=
  let d := (proofCols a A w).list.length
  let n := (privateW w).list.length + (inserted w).list.length * (d+(d+1))
  let i := W.nat (n+1+j.num+1+1)
  W.pair (rowAddr a A w e i) (.nat (j.num+1))

def merged (a A : ℕ) (g : W → W) (ctx : W) :=
  let w := ctx.fst
  let y := ctx.snd
  let rows := fun e => g (.pair (.pair w y.fst) e)
  let t := bank w.snd.fst.fst.fst (oldPins w) (useRow w y) (rowFlag a A w)
    rows (rowWire a A w) (rowAddr a A w)
  dense (tapeW a A w) t

theorem rowAddr_poly (ops : CheckOps m) (a A : ℕ)
    {x y z : W → W} (w : m.poly x) (e : m.poly y) (k : m.poly z) :
    m.poly (fun t => rowAddr a A (x t) (y t) (z t)) := by
  have h := m.add (m.add (m.len (m.compose w (oldPins_poly m)))
    (m.add (m.mul (address_poly w e) (m.len (m.compose w (cell_poly ops a A)))) k))
    (m.const (.nat 1))
  simp only [W.num] at h
  exact h

theorem rowWire_poly (ops : CheckOps m) (a A : ℕ)
    {x y z : W → W} (w : m.poly x) (e : m.poly y) (j : m.poly z) :
    m.poly (fun t => rowWire a A (x t) (y t) (z t)) := by
  have d := m.len (m.compose w (cols_poly ops a A))
  have o := m.const (.nat 1)
  have n := m.add (m.len (m.compose w (private_poly ops)))
    (m.mul (m.len (m.compose w (inserted_poly m))) (m.add d (m.add d o)))
  have h := m.add (m.add (m.add (m.add n o) j) o) o
  simp only [W.num] at h
  exact m.pair (rowAddr_poly ops a A w e h) (m.add j o)

theorem merged_poly (ops : CheckOps m) (a A : ℕ) {g : W → W} (known : m.poly g) :
    m.poly (merged a A g) := by
  have w := m.left m.identity
  have e := m.right m.identity
  have y := pre e
  have t := m.eq (oldY_poly (pre w) e) (m.right y)
  have f := rowAddr_poly ops a A (pre w) e (m.const (.nat 1))
  have r := m.compose (m.pair (m.pair (pre w) (m.left y)) e) known
  have h := bank_poly (m.left (m.left (m.left (m.right w)))) (m.compose w (oldPins_poly m))
    t f r (rowWire_poly ops a A (pre (pre w)) y e) (rowAddr_poly ops a A (pre (pre w)) y e)
  exact dense_poly (m.compose w (tapeW_poly ops a A)) h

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


theorem active_ok (x : (s.state.P.I × (d₀).D.R) × M.Y) (e : M.E) :
    (useRow w₀ (leftName s (E:=E) ok large x) (edgeId s e)).ok = true ↔
      M.game.right e = x.2 := by
  letI := s.eqY
  simp only [useRow,oldY_ok,leftName,suff,W.ok,decide_eq_true_eq,addr_eq]

end Next

end SharpFlow.Advice.Eliminate.GamePoly
