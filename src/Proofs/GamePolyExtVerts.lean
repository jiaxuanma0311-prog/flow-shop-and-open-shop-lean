import GamePolyExtend
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Extend
variable {J K U S : Type} [DecidableEq J] [DecidableEq K]
    {d l : ℕ} {input : U ↪ (Fin (d+1) → Bool)} {bits : S ↪ (Option K → Bool)}
    {g : (J → U) → Option S} (B : Chip l input bits g)
    (j : Work.Index J) (k : Work.Index K)

structure Fit (w : W) : Prop where
  top : w.fst = ids j.items.length
  outs : w.snd.fst = ids k.items.length
  cols : w.snd.snd.fst = ids (d+1)
  width : (t w).fst = .nat l
  read : ∀ x (i : Fin (d+1)), Slots.get (Slots.get (t w).snd.fst (addr j x)) (.nat i.val) =
      .nat (B.read x i).val
  yes : (t w).snd.snd.fst = .nat B.yes.val
  write : ∀ y, Slots.get (t w).snd.snd.snd (addr k y) = .nat (B.write (some y)).val

set_option quotPrecheck false
variable {w : W} (h : Fit B j k w)
local notation "I" => Work.Index.layout l d j k

theorem raw_ok (i : Fin l) : shift (.nat i.val) = addr I (Chip.raw i) := by
  simp only [shift,addr,W.num,Chip.raw,Work.Index.layout,Rank.present,idx_inl,idx_fin]

include h in
theorem out_ok (y : K) : out w (addr k y) = addr I (Chip.out y) := by
  simp only [out,h.width,addr,W.num,Chip.out,Work.Index.layout,Rank.present,idx_inr,idx_inl,
    Work.Index.size,Fintype.card_option,Fintype.card_fin]

include h in
theorem port_ok (x : J) (i : Fin (d+1)) (b : Bool) :
    port w (.pair (addr j x) (.nat i.val)) (if b then 1 else 0) = addr I (Chip.port x i b) := by
  simp only [port,h.width,h.cols,h.outs,ids_length,pref,suff,addr,W.num,Chip.port,Work.Index.layout,
    Rank.present,idx_inr,Rank.prod,idx_fin,Stepper.bidx]
  simp only [Work.Index.size,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]

include h in
theorem neg_ok (x : J) (i : Fin (d+1)) :
    neg w (.pair (addr j x) (.nat i.val)) =
      W.pair (addr I (Chip.port x i true)) (addr I (Chip.port x i false)) :=
  congrArg₂ W.pair (port_ok B j k h x i true) (port_ok B j k h x i false)

include h in
theorem connect_ok (x : J) (i : Fin (d+1)) :
    connect w (.pair (addr j x) (.nat i.val)) =
      W.pair (addr I (Chip.raw (B.read x i))) (addr I (Chip.port x i true)) := by
  simp only [connect,pref,suff,h.read]
  exact congrArg₂ W.pair (raw_ok j k _) (port_ok B j k h x i true)

include h in
theorem transfer_ok (y : K) :
    transfer w (addr k y) =
      W.pair (addr I (Chip.raw (B.write (some y)))) (addr I (Chip.out y)) := by
  rw [transfer,h.write]
  exact congrArg₂ W.pair (raw_ok j k _) (out_ok B j k h _)

include h in
theorem spans : covers (dims w) (fun p : J × Fin (d+1) =>
    W.pair (addr j p.1) (.nat p.2.val)) := by
  rw [dims,h.top,h.cols]
  exact pair_cover (index_cover j) (fin_covers (d+1))

end Extend

end SharpFlow.Advice.Eliminate.GamePoly
