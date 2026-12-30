import GamePolyLinks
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
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 12000

variable {L : Class} {m : Native L} {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {p : Parameters} {E : Work.Provider p} {Q : Tables E}
    {a : ℕ} {g : W → W}

def update (H : SharpFlow.Tests.Ports.Numbered.Provider) (a A : ℕ)
    (raw g : W → W) (x : W) :=
  let w := environment raw a x
  pack (sizes a A w) (.nat 0) (links H a A w) (symbols w)
    (seq ((leftIds w).list.map fun y => g (.pair w y)))

theorem update_poly (ops : CheckOps m) (ports : PortPoly.Routine m H)
    (r : Decode.Routine m Q) (a : ℕ) (hg : m.poly g) : m.poly (update H a p.A r.raw g) := by
  have u := m.pair (sizes_poly ops a p.A) (m.pair (m.const (.nat 0))
    (m.pair (links_poly ops ports a p.A) (m.pair (symbols_poly ops) (m.map (left_poly m) hg))))
  exact m.compose (f:=environment r.raw a)
    (g:=fun w => pack (sizes a p.A w) (.nat 0) (links H a p.A w) (symbols w)
      (seq ((leftIds w).list.map fun y => g (.pair w y)))) (environment_poly r ops a) u

/-- Outstanding internal task: the five gate predicates of a single new left row.
    The old state, unary scale and raw FHY returns are the only inputs. -/
def RowExact (H : SharpFlow.Tests.Ports.Numbered.Provider) (Q : Tables E)
    (ok : p.Fits a) (g : W → W) : Prop :=
  ∀ {M : Bundle} {u : ℕ} (s : Source M (u^8) a) (large : minimum p a ≤ u)
    (old : M.game.LocalSizes (u^8) a) (lbl : (decoder s (E:=E) ok large).D.Z ↪ W)
    (x : (s.state.P.I × (decoder s (E:=E) ok large).D.R) × M.Y),
    let v := (s.step H Q ok large old).source
    g (.pair (prepared s Q ok large lbl) (leftName s (E:=E) ok large x)) =
      gateTable v.state.I (v.masks x)

theorem assemble {M : Bundle} {u a : ℕ} (v : Source M u a) {a₀ a₁ a₂ a₃ a₄ : W}
    (e₀ : a₀ = dims v) (e₁ : output v = a₁)
    (e₂ : a₂ = tab v.state.order.E (edge v)) (e₃ : a₃ = tab v.letters (label v))
    (e₄ : a₄ = tab v.state.order.X fun x => gateTable v.state.I (v.masks x)) :
    pack a₀ a₁ a₂ a₃ a₄ = state v := by
  rw [e₀, ← e₁, e₂, e₃, e₄]
  rfl

theorem update_ok (r : Decode.Routine m Q) {ok : p.Fits a} (h : RowExact H Q ok g) :
    Loop.UpdateExact H Q (update H a p.A r.raw g) ok := by
  intro M u s large old
  obtain ⟨lbl,t⟩ := environment_ok s Q ok large r
  let w := prepared s Q ok large lbl
  let v := (s.step H Q ok large old).source
  have b := map_tab (left_ok s Q ok large lbl) (fun y => g (.pair w y))
    (g:=fun x => gateTable v.state.I (v.masks x)) (h s large old lbl)
  have r₀ := assemble v (sizes_ok s Q ok large H old lbl) (out_ok s Q ok large H old)
    (links_ok s Q ok large H old lbl) (symbols_ok s Q ok large H old lbl) b
  unfold update
  rw [t]
  exact r₀

open SharpFlow.Advice.Eliminate.Literature

theorem realize_if (ops : CheckOps m) (ports : PortPoly.Routine m H)
    (r : Decode.Routine m Q) {ok : p.Fits a} (hg : m.poly g) (h : RowExact H Q ok g)
    {z : ℕ} (ds : DS14) (hz : 1024*a ≤ z) :
    ∃ f, m.poly f ∧ ∀ (d : Closing.Codec.Data) (P : W)
      {t : ℕ} (_wp : P.list.length = t+1)
      (large : (minimum p a)^z ≤ t+1) (lo : t+1 ≤ (Input.body d).length)
      (hi : (Input.body d).length ≤ 2^(t+1)),
      f (.pair P (bits (Input.body d ++ d.w))) =
        Loop.frame (realize H Q d.F d.x d.v d.k ds ok hz large lo hi).source :=
  ⟨_,Loop.program_poly ops (update_poly ops ports r a hg) a (overhead a p.A) z,
   fun d P _ wp large lo hi =>
    Loop.realize_ok H Q ok (update_ok r h) d P wp ds hz large lo hi⟩

end Next

end SharpFlow.Advice.Eliminate.GamePoly
