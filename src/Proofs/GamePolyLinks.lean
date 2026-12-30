import GamePolyPins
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
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 12000

variable {L : Class} {m : Native L} {H : SharpFlow.Tests.Ports.Numbered.Provider}

theorem map_tab {X : Type} {xs : W} {I : Work.Index X} {l : X → W}
    (e : xs = tab I l) (f : W → W) {g : X → W} (t : ∀ x, f (l x) = g x) :
    seq (xs.list.map f) = tab I g := by
  rw [e,tab_list,List.map_map]
  exact congrArg seq (congrArg (fun h => I.items.map h) (show f ∘ l = g from funext t))

def links (H : SharpFlow.Tests.Ports.Numbered.Provider) (a A : ℕ) (w : W) :=
  seq ((edgeIds w).list.map fun e =>
    let y := endpoint H w e
    W.pair y.fst (.pair y.snd (seq ((fieldIds w).list.map (pinW H a A w e)))))

def symbols (w : W) :=
  let K := fieldIds w
  seq (K.list.map fun x => seq (K.list.map fun j => W.bit (decide (j=x))))

def sizes (a A : ℕ) (w : W) :=
  let q := fieldIds w
  W.pair (ids (edgeIds w).list.length)
    (.pair (ids (leftIds w).list.length) (.pair (ids (rightIds w).list.length)
      (.pair q (.pair (tapeW a A w) q))))

theorem links_poly (ops : CheckOps m) (ports : PortPoly.Routine m H) (a A : ℕ) :
    m.poly (links H a A) := by
  have y := endpoint_poly ops ports (m.left m.identity) (m.right m.identity)
  have b := m.map (pre (field_poly ops))
    (pinW_poly ops ports a A (m.left (m.left m.identity)) (m.right (m.left m.identity))
      (m.right m.identity))
  exact m.map (edge_poly ops) (m.pair (m.left y) (m.pair (m.right y) b))

theorem symbols_poly (ops : CheckOps m) : m.poly symbols :=
  m.map (field_poly ops) (m.map (pre (field_poly ops)) (m.eq (m.right m.identity)
    (m.right (m.left m.identity))))

theorem sizes_poly (ops : CheckOps m) (a A : ℕ) : m.poly (sizes a A) := by
  have q := field_poly ops
  exact m.pair (ids_poly (edge_poly ops)) (m.pair (ids_poly (left_poly m))
    (m.pair (ids_poly (right_poly ops)) (m.pair q (m.pair (tapeW_poly ops a A) q))))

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


theorem links_ok :
    links H a p.A w₀ = tab (s₁).state.order.E (edge s₁) := by
  unfold links
  refine map_tab (edge_ok s Q ok large lbl) _ (g:=edge s₁) ?_
  intro e
  rw [endpoint_ok s Q ok large H old lbl e]
  apply congrArg (W.pair (edge s₁ e).fst)
  apply congrArg (W.pair (edge s₁ e).snd.fst)
  letI := (s₁).eqI
  exact map_tab (field_ok s Q ok large lbl) _
    (g:=fun z => W.nat ((s₁).state.I.rank ((s₁).state.P.net.wires e z)).val)
    (pinW_ok s Q ok large H old lbl e)

theorem symbols_ok :
    symbols w₀ = tab (s₁).letters (label s₁) := by
  refine map_tab (field_ok s Q ok large lbl) _ (g:=label s₁) ?_
  intro x
  refine map_tab (field_ok s Q ok large lbl) _ (g:=fun j => W.bit (decide (j=x))) ?_
  intro j
  exact congrArg W.bit (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,rankQ,addr_eq]))

theorem sizes_ok : sizes a p.A w₀ = dims s₁ := by
  unfold sizes
  rw [edge_ok,left_ok,right_ok,fieldW_ok,tapeW_ok s Q ok large H old lbl]
  simp only [tab_list,List.length_map]
  rfl

theorem out_ok : output s₁ = W.nat 0 := rfl

end Next

end SharpFlow.Advice.Eliminate.GamePoly
