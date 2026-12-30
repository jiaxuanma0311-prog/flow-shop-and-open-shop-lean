import CurrentCostOpenBuild
import CurrentCostOpenOther
import CurrentCostOpenCheck
import CurrentCostOpenBounds
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n : Nat} {x : W} {a b c : P} {s : Site n} {e : Ev n} {i j k : Col n}
def toPeer (d s e : P) := otherP (countP d s) (slotP d s) (placeP d s e) s e
def toEvents (d s : P) := eventsP d (frameP d (countP d s) s)
def toLive (d s : P) := aliveP (countP d s) s

theorem toPeer_at (h : a.go n x = dat (i,j,k)) (hs : b.go n x = codeNode s)
    (he : c.go n x = codeEvent e) :
    (toPeer a b c).go n x = codeNode (peer i j k s e) := by
  rw [← probe_peer i j k s e]
  exact other_at (count_at h hs) (slot_at h hs) (place_at h hs he) hs he

theorem toEvents_at (h : a.go n x = dat (i,j,k)) (hs : b.go n x = codeNode s) :
    (toEvents a b).go n x = codeList codeEvent (pattern i j k (frame i j k s)) := by
  rw [← probe_frame i j k s .empty]
  exact events_at h (frame_at h (count_at h hs) hs)

def inspectP (d s e : P) :=
  let y := toPeer d s e
  checkP s e y (toLive d y) (toEvents d y) (toPeer d y e)

theorem inspect_at (h : a.go n x = dat (i,j,k)) (hs : b.go n x = codeNode s)
    (he : c.go n x = codeEvent e) :
    (inspectP a b c).go n x = W.bit (Sparse.test i j k s e) := by
  have hp := toPeer_at h hs he
  have hl := alive_at (count_at h hp) hp
  have hm := check_at hs he hp hl (toEvents_at h hp) (toPeer_at h hp he)
  have z := probe_live i j k (peer i j k s e) e
  change decide (Sparse.alive _ _) = true ↔ _ at z
  simp only [Instr.eval,z] at hm
  exact hm

def outgoingP (d s : P) :=
  let base := P.arg.l.bind d
  let z := P.arg.l.bind s
  let ev := P.arg.r
  ((toEvents d s).keep (inspectP base z ev)).map (edge z (toPeer base z ev) ev)

theorem outgoing_at (h : a.go n x = dat (i,j,k)) (hs : b.go n x = codeNode s) :
    (outgoingP a b).go n x = codeList recd (outgoing i j k s) := by
  have hb (u : Ev n) : (P.arg.l.bind a).go n (.pair x (codeEvent u)) = dat (i,j,k) := h
  have hz (u : Ev n) : (P.arg.l.bind b).go n (.pair x (codeEvent u)) = codeNode s := hs
  have he (u : Ev n) : P.arg.r.go n (.pair x (codeEvent u)) = codeEvent u := rfl
  have ht := keep_at (toEvents_at h hs) (fun u => inspect_at (hb u) (hz u) (he u))
  exact map_at ht (fun u => edge_at (hz u) (toPeer_at (hb u) (hz u) (he u)) (he u))

def arrowsP := (nodesP .arg).flat (outgoingP P.arg.l P.arg.r)
theorem arrows_at (i j k : Col n) :
    arrowsP.go n (dat (i,j,k)) = codeList recd (arrows i j k) := by
  have h : P.arg.go n (dat (i,j,k)) = dat (i,j,k) := rfl
  unfold arrowsP arrows
  apply flat_at (nodes_at h)
  intro u
  apply outgoing_at <;> rfl

abbrev codeDense := codeList (codeList W.nat)
def matrixP := (arrowsP.pair (indicesP .arg)).bind rowsP

theorem matrix_at (i j k : Col n) :
    matrixP.go n (dat (i,j,k)) = codeDense (emit i j k).1 := by
  have h : P.arg.go n (dat (i,j,k)) = dat (i,j,k) := rfl
  rw [matrixP,P.go,P.go,arrows_at,indices_at h,rows_at,(emit_spec i j k).1]
  simp only [cell_value,materialize,codeDense]

def threeColumnP := normalizeP.bind matrixP
theorem matrix_compiled (u v z : Column n) :
    threeColumnP.go n (codeInput (u,v,z)) = codeDense (transform u v z).1 := by
  rw [threeColumnP,P.go,norm_at,matrix_at]
  rfl

#print axioms matrix_compiled

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
