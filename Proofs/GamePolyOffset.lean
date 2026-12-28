import GamePolyEndpoints
import GamePolyRank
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
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 10000
variable {L : Class} {m : Native L}

def address (w e : W) :=
  W.nat ((Move.fibre w.snd.fst.fst.fst (oldY w) e).list.idxOf e)

theorem address_poly {x y : W → W} (w : m.poly x) (e : m.poly y) :
    m.poly (fun s => address (x s) (y s)) :=
  m.pos e (Move.fibre_poly (m.left (m.left (m.left (m.right w))))
    (oldY_poly (pre w) (m.right m.identity)) e)

theorem offset {M : Bundle} {u a h : ℕ} (r : M.Input u a h)
    {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq r.J]
    (j : Work.Index r.J) (i : Work.Index X) (b : Work.Index Y)
    (row : Fin ((u^8)^24)) (pos : r.J) (k z : ZMod r.q) :
    idx (Work.Index.tape (r:=r) j i b)
      (some (.inr (row, some (.inr (.inl (pos,k,Fin.last (r.d+1),z)))))) =
      Fintype.card Y + (row.val*Fintype.card (Check.Cell r X) +
        (Fintype.card X + (idx j pos * (r.q * ((r.d+2)*r.q)) +
          (idx (Work.Index.field r.q) k * ((r.d+2)*r.q) +
            ((r.d+1)*r.q + idx (Work.Index.field r.q) z))) + 1)) + 1 := by
  simp only [Work.Index.tape,Rank.present,Rank.prod,idx_inr,idx_fin,Work.Index.size]
  simp only [Work.Index.cells,Rank.present,Rank.prod,idx_inr,idx_inl,idx_fin,Work.Index.size,
    Fintype.card_prod,Fintype.card_fin,ZMod.card,Fin.val_last]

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


theorem address_ok (e : M.E) :
    letI := s.eqY
    letI := s.eqE
    address w₀ (edgeId s e) = .nat ((s.state.order.address old).code e).val := by
  letI := s.eqY
  letI := s.eqE
  have eq (x y : M.E) : oldY w₀ (edgeId s x) = oldY w₀ (edgeId s y) ↔ M.game.right x = M.game.right y := by
    rw [oldY_ok,oldY_ok,addr_eq]
  have inj : Function.Injective (edgeId s) := by
    intro x y
    exact (addr_eq _ _ _).mp
  change W.nat ((Move.fibre (ids s.state.order.E.items.length) (oldY w₀) (edgeId s e)).list.idxOf
    (edgeId s e)) = _
  rw [ids_addr]
  change W.nat ((Move.fibre (tab s.state.order.E (edgeId s)) (oldY w₀) (edgeId s e)).list.idxOf (edgeId s e)) = _
  rw [Move.fibre_ok s.state.order.E M.game.right (edgeId s) _ eq e]
  exact congrArg W.nat (Book.locate (s.state.order.E.fibre M.game.right (M.game.right e))
    (f:=fun y => edgeId s y.val) (inj.comp Subtype.val_injective) ⟨e,rfl⟩)

end Next

end SharpFlow.Advice.Eliminate.GamePoly
