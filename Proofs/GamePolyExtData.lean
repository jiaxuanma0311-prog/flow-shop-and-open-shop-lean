import GamePolyEngine
import GamePolyExtProof
import GamePolyPortsData
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Extend

def privateLen (a A : ℕ) (w : W) :=
  let d := (Next.proofCols a A w).list.length
  W.nat ((Next.privateW w).list.length + (Next.inserted w).list.length * (d+(d+1)))

def offset (w : W) :=
  (dimensions w.snd).snd.snd.snd.list.length

def writeTable (w : W) :=
  seq ((Next.oldPins w).list.map (fun v => W.nat (offset w+(v.num+1+1))))

def rowData (x : W) :=
  Incidence.row x.fst.fst.snd x.snd x.fst.snd

def config (a A : ℕ) (x : W) :=
  let w := x.fst.fst
  let data := rowData x
  pack (Next.inserted w) (Next.oldPins w) (Next.proofCols a A w)
    (privateLen a A w) data.snd.snd.fst data.snd.fst (writeTable w)

def inputData (x : W) := Next.context x.fst.fst x.fst.snd x.snd

def program (a A : ℕ) (guard : W → W) (x : W) :=
  circuit (config a A x) (guard (inputData x))

variable {L : Class} {m : Native L}

theorem private_poly (ops : CheckOps m) (a A : ℕ) : m.poly (privateLen a A) := by
  have d := m.len (Next.cols_poly ops a A)
  have z := m.add (m.len (Next.private_poly ops))
    (m.mul (m.len (Next.inserted_poly m)) (m.add d (m.add d (m.const (.nat 1)))))
  simp only [W.num] at z
  exact z

theorem writes_poly (m : Native L) : m.poly writeTable := by
  have r := m.right (m.right (m.right (m.compose (m.right m.identity) (dimensions_poly m))))
  have o := m.const (.nat 1)
  have p := m.add (pre (m.len r)) (m.add (m.add (m.right m.identity) o) o)
  simp only [W.num] at p
  exact m.map (Next.oldPins_poly m) p

theorem config_poly (ops : CheckOps m) (a A : ℕ) : m.poly (config a A) := by
  have f := m.left m.identity
  have w := m.left f
  have d := m.right (row_poly (m.right w) (m.right m.identity) (m.right f))
  exact m.pair (m.compose w (Next.inserted_poly m))
    (m.pair (m.compose w (Next.oldPins_poly m))
      (m.pair (m.compose w (Next.cols_poly ops a A))
        (m.pair (m.compose w (private_poly ops a A))
          (m.pair (m.left (m.right d)) (m.pair (m.left d) (m.compose w (writes_poly m)))))))

theorem program_poly (ops : CheckOps m) (a A : ℕ) {g : W → W} (h : m.poly g) :
    m.poly (program a A g) := by
  have f := m.left m.identity
  have v : m.poly inputData :=
    m.pair (m.right (m.left f)) (m.pair (m.right m.identity) (m.right f))
  exact circuit_poly (config_poly ops a A) (m.compose v h)

end Extend

end SharpFlow.Advice.Eliminate.GamePoly
