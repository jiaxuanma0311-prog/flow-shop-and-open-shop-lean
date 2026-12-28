import GamePolyBankAddr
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

section
variable {M : Bundle} {u a h : ℕ} (r : M.Input u a h) {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq r.J]
    (j : Work.Index r.J) (i : Work.Index X) (b : Work.Index Y)

theorem tapeLocal (row : Fin ((u^8)^24)) (x : Check.Cell r X) :
    addr (Work.Index.tape (r:=r) j i b) (some (.inr (row,x))) =
      W.nat (Fintype.card Y + (row.val * Fintype.card (Check.Cell r X) +
        idx (Work.Index.cells (r:=r) j i) x) + 1) := by
  simp only [addr,Work.Index.tape,Rank.present,Rank.prod,idx_inr,idx_fin,Work.Index.size]

omit [Fintype X] [Fintype Y] in
theorem tapeShared (k : Y) :
    addr (Work.Index.tape (r:=r) j i b) (some (.inl k)) = W.nat (idx b k + 1) := by
  simp only [addr,Work.Index.tape,Rank.present,idx_inl]

omit [Fintype X] in
theorem tapPin (x : X) :
    addr (Work.Index.cells (r:=r) j i) (Check.pin x) = W.nat (idx i x + 1) := by
  simp only [addr,Work.Index.cells,Check.pin,Rank.present,idx_inl]

end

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

local notation "i₀" => Work.Index.layout (Batch.guardedLength s.state.P d₀) d₁ (d₀).query s.state.J
local notation "T₀" => Work.Index.tape (r:=(q₀).r) (d₀).query i₀ s.state.J
local notation "C₀" => Work.Index.cells (r:=(q₀).r) (d₀).query i₀

theorem rowAddr_ok (e : M.E) (x : Check.Cell (q₀).r L₀) :
    letI := (q₀).eqJ
    letI := s.eqJ
    letI := s.eqE
    letI := s.eqY
    rowAddr a p.A w₀ (edgeId s e) (addr C₀ x) =
      addr T₀ (some (.inr ((s.state.order.address old).code e,x))) := by
  letI := (q₀).eqJ
  letI := s.eqJ
  letI := s.eqE
  letI := s.eqY
  rw [rowAddr,address_ok s Q ok large old,oldPins_ok,cell_ok s Q ok large H lbl,
    tapeLocal (q₀).r (d₀).query i₀ s.state.J]
  rfl

theorem flag_ok (e : M.E) :
    letI := (q₀).eqJ
    letI := s.eqJ
    letI := s.eqE
    letI := s.eqY
    rowFlag a p.A w₀ (edgeId s e) =
      addr T₀ (some (.inr ((s.state.order.address old).code e,Check.pin none))) := by
  letI := (q₀).eqJ
  letI := s.eqJ
  letI := s.eqE
  letI := s.eqY
  rw [←rowAddr_ok s Q ok large H old lbl e, tapPin (q₀).r (d₀).query i₀ none]
  simp only [Work.Index.layout,Rank.absent,rowFlag]

theorem rowWire_ok (e : M.E) (j : s.state.P.J) :
    letI := (q₀).eqJ
    letI := s.eqJ
    letI := s.eqE
    letI := s.eqY
    rowWire a p.A w₀ (edgeId s e) (addr s.state.J j) =
      W.pair (addr T₀ (some (.inr ((s.state.order.address old).code e,Check.pin (Chip.out j)))))
        (addr T₀ (some (.inl j))) := by
  letI := (q₀).eqJ
  letI := s.eqJ
  letI := s.eqE
  letI := s.eqY
  rw [←rowAddr_ok s Q ok large H old lbl e, tapPin (q₀).r (d₀).query i₀,
    tapeShared (q₀).r (d₀).query i₀ s.state.J]
  simp only [rowWire,cols_ok,private_ok,inserted_ok,Work.Index.layout,Chip.out,Rank.present,idx_inr,
    idx_inl,Work.Index.size,Fintype.card_option,Fintype.card_fin,Batch.guardedLength,Raw.Wires,
    Fintype.card_sum,Fintype.card_prod]
  rfl

end Next

end SharpFlow.Advice.Eliminate.GamePoly
