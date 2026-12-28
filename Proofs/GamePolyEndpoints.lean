import GamePolyNext
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence
namespace Next
open SharpFlow.Tests.Ports.Numbered (degreeOf)
variable {H : SharpFlow.Tests.Ports.Numbered.Provider} {L : Class} {m : Native L}
def rotated (H : SharpFlow.Tests.Ports.Numbered.Provider) (w e : W) := jump H w e.snd.snd e.fst
def oldY (w i : W) := (Slots.get w.snd.fst.snd.snd.fst i).snd.fst
def endpoint (H : SharpFlow.Tests.Ports.Numbered.Provider) (w e : W) :=
  let y := rotated H w e
  let l := W.pair y.snd.snd (oldY w y.snd.fst)
  let r := W.pair e.snd.snd e.snd.fst
  W.pair (.nat ((leftIds w).list.idxOf l)) (.nat ((rightIds w).list.idxOf r))

variable {f g : W → W}

theorem rotated_poly (ops : CheckOps m) (ports : PortPoly.Routine m H)
    (w : m.poly f) (e : m.poly g) : m.poly fun s => rotated H (f s) (g s) :=
  jump_poly H ops ports w (m.right (m.right e)) (m.left e)

theorem oldY_poly (w : m.poly f) (i : m.poly g) :
    m.poly fun s => oldY (f s) (g s) :=
  m.left (m.right (get_poly (m.left (m.right (m.right (m.left (m.right w))))) i))

theorem endpoint_poly (ops : CheckOps m) (ports : PortPoly.Routine m H)
    (w : m.poly f) (e : m.poly g) : m.poly fun s => endpoint H (f s) (g s) := by
  have y := rotated_poly ops ports w e
  have l := m.pair (m.right (m.right y)) (oldY_poly w (m.left (m.right y)))
  have r := m.pair (m.right (m.right e)) (m.left (m.right e))
  exact m.pair (m.pos l (m.compose w (left_poly m))) (m.pos r (m.compose w (right_poly ops)))

variable {M : Bundle} {u a : ℕ} (s : Source M (u^8) a)
    {p : Parameters} {E : Work.Provider p} (Q : Tables E)
    (ok : p.Fits a) (large : minimum p a ≤ u)
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (old : M.game.LocalSizes (u^8) a)
local notation "d₀" => decoder s (E:=E) ok large
local notation "v₀" => Q.scale ok large s.state.P
local notation "s₁" => Build.Update.source (s.step H Q ok large old)

abbrev Arc {E' C k : ℕ} (s : Source M (u^8) a)
    (D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) E' C k (Alphabet M)) :=
  Fin (degreeOf u) × ZMod (Trial.candidate (u^8)) × Item s D

variable (lbl : (decoder s (E:=E) ok large).D.Z ↪ W)
local notation "w₀" => prepared s Q ok large lbl

theorem oldY_ok (e : M.E) :
    letI := s.eqY
    oldY w₀ (edgeId s e) = addr s.state.order.Y (M.game.right e) := by
  letI := s.eqY
  exact congrArg (fun t : W => t.snd.fst) (read_edge s e)

noncomputable def original (e : Arc s d₀) : Item s d₀ :=
  letI := (d₀).eqR
  letI := (d₀).eqJ
  letI := (d₀).eqZ
  letI := s.eqE
  letI := s.eqX
  letI := s.eqI
  let z := (answers s d₀ (available large).2.1 ok.1).decoder.compose.right
  (Work.Ports.moveAt H (axis s d₀) z u (z e.2.2) ⟨e.2.2,rfl⟩ e.1).val

theorem rotation_ok (e : Arc s d₀) :
    rotated H w₀ (edgeName s (E:=E) ok large e) =
      addrRow s d₀ (original s (E:=E) ok large H e) :=
  jump_ok s v₀ lbl (available large).2.1 ok.1 H (available large).1 e.2.2 e.1

theorem endpoint_ok (e : Arc s d₀) :
    endpoint H w₀ (edgeName s (E:=E) ok large e) =
      .pair (edge s₁ e).fst (edge s₁ e).snd.fst := by
  letI := (d₀).eqR
  letI := (d₀).eqJ
  letI := s.eqE
  letI := s.eqY
  letI := s.eqI
  let w := original s (E:=E) ok large H e
  let y := (w.2.2,M.game.right w.2.1)
  let z := (e.2.2,e.2.1)
  rw [endpoint,rotation_ok,left_ok,right_ok]
  change W.pair (.nat ((tab ((s.state.I.prod (d₀).seed).prod s.state.order.Y) (leftName s (E:=E) ok large)).list.idxOf
    (.pair (seedName s (E:=E) ok large w.2.2) (oldY w₀ (edgeId s w.2.1)))))
    (.nat ((tab ((axis s d₀).prod (phy (available large).1)) (rightName s (E:=E) ok large)).list.idxOf
      (rightName s (E:=E) ok large z))) = _
  rw [oldY_ok]
  have l := Book.locate ((s.state.I.prod (d₀).seed).prod s.state.order.Y)
    (left_inj s (E:=E) ok large) y
  have r := Book.locate ((axis s d₀).prod (phy (available large).1)) (right_inj s (E:=E) ok large) z
  exact congrArg₂ W.pair (congrArg W.nat l) (congrArg W.nat r)

end Next

end SharpFlow.Advice.Eliminate.GamePoly
