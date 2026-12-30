import GamePolyPlug
import GamePolyGuard
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse Next
namespace Execute
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 12000
variable {L : Class} {m : Native L} {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {p : Parameters} {E : Work.Provider p} {Q : Tables E}
    {a z : ℕ}

def body (a A : ℕ) := checked a A (Extend.program a A GuardStep.run)
def one (H : SharpFlow.Tests.Ports.Numbered.Provider) (raw : W → W) (a A : ℕ) :=
  update H a A raw (merged a A (body a A))
def program (H : SharpFlow.Tests.Ports.Numbered.Provider) (raw : W → W) (a A z : ℕ) :=
  Loop.program (one H raw a A) a (overhead a A) z

theorem body_ok (H : SharpFlow.Tests.Ports.Numbered.Provider) (Q : Tables E) (ok : p.Fits a) :
    BodyExact H Q ok (body a p.A) := by
  rintro M u s large lbl ⟨i,ρ⟩ e
  exact plug s Q ok large H lbl e i ρ GuardStep.run
    (GuardStep.run_ok s (Q.scale ok large s.state.P) lbl (available large).2.1 ok.1 e i ρ)

theorem one_ok (H : SharpFlow.Tests.Ports.Numbered.Provider) (r : Decode.Routine m Q)
    (ok : p.Fits a) : Loop.UpdateExact H Q (one H r.raw a p.A) ok :=
  step_from_body r (body_ok H Q ok)

theorem one_poly (ops : CheckOps m) (ports : PortPoly.Routine m H)
    (r : Decode.Routine m Q) (a : ℕ) :
    m.poly (one H r.raw a p.A) :=
  update_poly ops ports r a (merged_poly ops a p.A
    (checked_poly ops a p.A (Extend.program_poly ops a p.A (GuardStep.run_poly ops))))

/-- The gate relation is independent of the graph implementation and
    the FHY routine once their per-round outputs are present. -/
theorem rows (ops : CheckOps m) (_gen : PortPoly.Routine m H)
    (_dec : Decode.Routine m Q) {a} (ok : p.Fits a) :
    ∃ g, m.poly g ∧ Next.RowExact H Q ok g := by
  have hg := merged_poly ops a p.A
    (checked_poly ops a p.A (Extend.program_poly ops a p.A (GuardStep.run_poly ops)))
  exact ⟨_,hg,row_from_body (body_ok H Q ok)⟩

theorem exact_update (ops : CheckOps m) (gen : PortPoly.Routine m H)
    (dec : Decode.Routine m Q) {a} (ok : p.Fits a) :
    ∃ f, m.poly f ∧ Loop.UpdateExact H Q f ok :=
  ⟨_,one_poly ops gen dec a,one_ok H dec ok⟩

theorem program_poly (ops : CheckOps m) (ports : PortPoly.Routine m H)
    (r : Decode.Routine m Q) (a z : ℕ) :
    m.poly (program H r.raw a p.A z) :=
  Loop.program_poly ops (one_poly ops ports r a) a (overhead a p.A) z

open SharpFlow.Advice.Eliminate.Literature

theorem program_ok (H : SharpFlow.Tests.Ports.Numbered.Provider) (r : Decode.Routine m Q)
    (ok : p.Fits a) (d : Closing.Codec.Data) (P : W)
    {t : ℕ} (wp : P.list.length = t+1) (ds : DS14) (hz : 1024*a ≤ z)
    (large : (minimum p a)^z ≤ t+1) (lo : t+1 ≤ (Input.body d).length)
    (hi : (Input.body d).length ≤ 2^(t+1)) :
    program H r.raw a p.A z (.pair P (bits (Input.body d ++ d.w))) =
      Loop.frame (realize H Q d.F d.x d.v d.k ds ok hz large lo hi).source :=
  Loop.realize_ok H Q ok (one_ok H r ok) d P wp ds hz large lo hi

theorem realize_poly (ops : CheckOps m) (ports : PortPoly.Routine m H)
    (r : Decode.Routine m Q) (ok : p.Fits a) (ds : DS14) (hz : 1024*a ≤ z) :
    ∃ f, m.poly f ∧ ∀ (d : Closing.Codec.Data) (P : W)
      {t : ℕ} (_wp : P.list.length = t+1)
      (large : (minimum p a)^z ≤ t+1) (lo : t+1 ≤ (Input.body d).length)
      (hi : (Input.body d).length ≤ 2^(t+1)),
      f (.pair P (bits (Input.body d ++ d.w))) =
        Loop.frame (realize H Q d.F d.x d.v d.k ds ok hz large lo hi).source :=
  ⟨_,program_poly ops ports r a z,fun d P _ wp large lo hi =>
    program_ok H r ok d P wp ds hz large lo hi⟩

end Execute

end SharpFlow.Advice.Eliminate.GamePoly
