import GamePolyStepIndex
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Stepper
variable {M : Bundle} {u a h l : ℕ} (r : M.Input u a h)
  {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq r.J]
  (j : Work.Index r.J) (b : Work.Index Y)

def dims (l : ℕ) (j : Work.Index r.J) (b : Work.Index Y) :=
  pkt (ids j.items.length) (ids r.q) (ids (r.d+1))
    (ids (Work.Index.layout l r.d j b).items.length)

set_option quotPrecheck false
local notation "C" => Work.Index.cells (r:=r) j (Work.Index.layout l r.d j b)
local notation "w" => dims r l j b
local notation "a₁" => addr j

omit [Fintype Y] [DecidableEq Y] [DecidableEq r.J] in
theorem value_ok (hu : 16 ≤ u) (k : ZMod r.q) (i : Fin (r.d+1)) (s t : ZMod r.q) :
    value w (.nat k.val) (.nat i.val) (.nat s.val) (.nat t.val) = W.nat (s+t*r.direct hu i k).val := by
  simp only [value,dims,pkt,field,cols,suff,pref,W.num,ids_length,Weights.direct r hu,
    ZMod.val_add,ZMod.val_mul]

omit [Fintype Y] in
theorem phase_ok (x : r.J) (k : ZMod r.q) (i : Fin (r.d+2)) (s : ZMod r.q) :
    phase w (a₁ x) (.nat k.val) (.nat i.val) (.nat s.val) =
      addr C (Check.state x k i s) := by
  simp only [phase,dims,pkt,field,cols,core,suff,pref,ids_length,addr,Check.state,Work.Index.cells,
    Rank.present,idx_inl,idx_inr,Rank.prod,idx_fin,Weights.field_val,Work.Index.size,
    Fintype.card_prod,Fintype.card_fin,ZMod.card,W.num]

omit [Fintype Y] in
theorem hit_ok (x : r.J) (k : ZMod r.q) (i : Fin (r.d+1)) (s t : ZMod r.q) :
    hit w (a₁ x) (.nat k.val) (.nat i.val) (.nat s.val) (.nat t.val) =
      addr C (Check.hit x k i s t) := by
  simp only [hit,dims,pkt,field,cols,core,ports,suff,pref,ids_length,addr,Check.hit,Work.Index.cells,
    Rank.present,idx_inl,idx_inr,Rank.prod,idx_fin,Weights.field_val,Work.Index.size,
    Fintype.card_prod,Fintype.card_fin,ZMod.card,W.num]

theorem bidx (v : Bool) : idx Work.Index.bool v = (if v then 1 else 0) := by
  cases v <;> rfl

theorem yes_ok (x : r.J) (i : Fin (r.d+1)) (t : ZMod r.q) :
    yes w (a₁ x) (.nat i.val) (.nat t.val) =
      addr (Work.Index.layout l r.d j b) (Chip.field x i t) := by
  have h1 : t.val = 1 ↔ t = 1 := by
    rw [← (ZMod.val_injective r.q).eq_iff, ZMod.val_one]
  have h0 : t.val = 0 ↔ t = 0 := by
    rw [← (ZMod.val_injective r.q).eq_iff, ZMod.val_zero]
  simp only [yes,dims,pkt,ports,cols,core,suff,pref,ids_length,W.nat.injEq,h1,h0,Chip.field]
  split
  · simp only [addr,W.num,Work.Index.layout,Chip.port,Rank.present,idx_inr,Rank.prod,idx_fin,
      Work.Index.size,Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,
      Fintype.card_bool,bidx,if_true]
    congr 1
    omega
  · split
    · simp only [addr,W.num,Work.Index.layout,Chip.port,Rank.present,idx_inr,Rank.prod,idx_fin,
        Work.Index.size,Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,
        Fintype.card_bool,bidx,Bool.false_eq_true,if_false]
      congr 1
      omega
    · simp [addr,Work.Index.layout,Chip.low]

omit [Fintype Y] in
theorem pin_ok (x : Chip.Layout l r.J Y r.d) :
    pin (addr (Work.Index.layout l r.d j b) x) = addr C (Check.pin x) :=
  (Next.tapPin r j (Work.Index.layout l r.d j b) x).symm

end Stepper

end SharpFlow.Advice.Eliminate.GamePoly
