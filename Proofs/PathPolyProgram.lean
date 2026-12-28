import PathPolyAdjust
import PathPolyScale
import PathPolyLoop
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open PathWork
open SharpFlow.Tests.Ports.Numbered
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000

/-- The control parameters are recomputed from the length of the
original SAT input. Only the four data fields of the seed record are
read by the traversal, so malformed fields cannot increase the tree
height, iteration count or number of layers. -/
def root (b P : ℕ) (params : W) :=
  Cell.initial (PathWork.depth b P) (SafeScan.lookup params 7).num 0
    (SafeScan.lookup params 8).num (SafeScan.lookup params 6).num
    (blocks b P) (SafeScan.lookup params 9).num

def scenario (b P : ℕ) (data : Input) : Env :=
  ⟨data,P.log2,turnsCount P,PathWork.depth b P,rowsize b P⟩

def run (b P : ℕ) (data : Input) (params : W) :=
  nums (answer (scenario b P data) (root b P params))

theorem projects (P e z : ℕ) (a : Input) :
    run 26 P a (seedParams P e z) = nums (produce a 26 P e z).xs := by
  simp only [run,root,seedParams,SafeScan.lookup,list_seq,scenario,answer,produce]
  rfl

theorem initial_poly (h : CheckOps m) {u v : W → W} (hu : m.poly u) (hv : m.poly v)
    (hp : ∀ s, 2 ≤ (u s).list.length) (b : ℕ) (data : W → Input) :
    m.poly (fun s => code (scenario b (u s).list.length (data s))
      (root b (u s).list.length (v s))) := by
  have field (i : ℕ) := SafeScan.numeral (m.key hv (m.const (.nat i)) (m.const .nil))
  have z := m.const (.nat 0)
  exact m.pair (m.pair (m.pair z (SafeScan.label_poly h hu b)) (m.pair (field 6) z))
    (m.pair (m.pair (SeedProgram.blocks_poly h hu b) (SeedProgram.divisor_poly h hu hp b))
      (m.pair (m.pair (field 9) (field 7)) (m.pair (field 8) z)))

theorem run_poly (h : CheckOps m) {x v : W → W} {data : W → Input} (hx : m.poly x)
    (hv : m.poly v) (hd : m.poly (fun s => encode (data s))) (b : ℕ) :
    m.poly (fun s => run b (Prime.row (x s).list.length+2) (data s) (v s)) := by
  obtain ⟨r,hr,eq⟩ := SafeScan.row_count h hx
  let u := fun s => nums (List.range (1*(r s).list.length+2))
  have hu : m.poly u := m.tabs hr 1 2
  have sz (s : W) : (u s).list.length = (r s).list.length+2 := by
    simp only [u,nums,list_seq,List.length_map,List.length_range,one_mul]
  have hp (s : W) : 2 ≤ (u s).list.length := by rw [sz];omega
  have turn : m.poly (fun s => nums (List.range (turnsCount (u s).list.length))) := by
    simp only [sz]
    exact RowProgram.turn_indices h hr
  have worlds : m.poly (fun s => world (scenario b (u s).list.length (data s))) :=
    m.pair hd (m.pair (graph_power h hu) (m.pair (row_power h hu b hp) turn))
  have price := clock_list h hu hx (fun s => by rw [sz,eq]) b
  have res := compute h worlds (initial_poly h hu hv hp b data)
    (fun _ => initial_fit _ _ _ _ _ _ _ _) (clock_num h hu b) price (fun _ => le_rfl)
  simp only [sz,eq] at res
  exact res

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
