import GamePolyExtVerts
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

theorem circuit_ok {w src : W} (h : Fit B j k w)
    (h₀ : Lists B.net (fun i => W.nat i.val) src) :
    Lists B.extend (addr (Work.Index.layout l d j k)) (circuit w src) := by
  let I := Work.Index.layout l d j k
  have r := warp_ok h₀ (f:=shift) (b:=fun i => addr I (Chip.raw i)) (raw_ok j k)
  have y : shift (t w).snd.snd.fst = addr I (Chip.raw B.yes) := by rw [h.yes]; exact raw_ok j k _
  have n : W.nat 1 = addr I Chip.low := by
    simp only [I,addr,Chip.low,Work.Index.layout,Rank.present,Rank.absent,idx_inl]
  have m : covers w.snd.fst (addr k) := by rw [h.outs]; exact index_cover k
  have p := spans B j k h
  constructor <;> intro z <;> simp only [circuit,nets,pref,suff,concat_ok,unit_ok,
    r.band,r.inv,r.copy,r.one,r.zero,Chip.extend]
  · constructor
    · rintro ⟨x,y,t,v,rfl⟩; exact ⟨_,_,_,⟨x,y,t,v,rfl,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,_,_,⟨x,y,t,v,rfl,rfl,rfl⟩,rfl⟩; exact ⟨x,y,t,v,rfl⟩
  · rw [image_ok p]
    constructor
    · rintro (⟨x,y,v,rfl⟩|⟨⟨x,i⟩,rfl⟩)
      · exact ⟨_,_,.inl ⟨x,y,v,rfl,rfl⟩,rfl⟩
      · exact ⟨_,_,.inr ⟨x,i,rfl,rfl⟩,neg_ok B j k h x i⟩
    · rintro ⟨_,_,(⟨x,y,v,rfl,rfl⟩|⟨x,i,rfl,rfl⟩),rfl⟩
      · exact .inl ⟨x,y,v,rfl⟩
      · exact .inr ⟨(x,i),(neg_ok B j k h x i).symm⟩
  · rw [image_ok m,image_ok p]
    constructor
    · rintro (⟨x,y,v,rfl⟩|(⟨q,rfl⟩|⟨⟨x,i⟩,rfl⟩))
      · exact ⟨_,_,.inl ⟨x,y,v,rfl,rfl⟩,rfl⟩
      · exact ⟨_,_,.inr (.inl ⟨q,rfl,rfl⟩),transfer_ok B j k h q⟩
      · exact ⟨_,_,.inr (.inr ⟨x,i,rfl,rfl⟩),connect_ok B j k h x i⟩
    · rintro ⟨_,_,(⟨x,y,v,rfl,rfl⟩|(⟨q,rfl,rfl⟩|⟨x,i,rfl,rfl⟩)),rfl⟩
      · exact .inl ⟨x,y,v,rfl⟩
      · exact .inr (.inl ⟨q,(transfer_ok B j k h q).symm⟩)
      · exact .inr (.inr ⟨(x,i),(connect_ok B j k h x i).symm⟩)
  · constructor
    · rintro (⟨x,v,rfl⟩|rfl)
      · exact ⟨_,.inl ⟨x,v,rfl⟩,rfl⟩
      · exact ⟨_,.inr rfl,y⟩
    · rintro ⟨_,(⟨x,v,rfl⟩|rfl),rfl⟩
      · exact .inl ⟨x,v,rfl⟩
      · exact .inr y.symm
  · constructor
    · rintro (⟨x,v,rfl⟩|rfl)
      · exact ⟨_,.inl ⟨x,v,rfl⟩,rfl⟩
      · exact ⟨_,.inr rfl,n⟩
    · rintro ⟨_,(⟨x,v,rfl⟩|rfl),rfl⟩
      · exact .inl ⟨x,v,rfl⟩
      · exact .inr n.symm

end Extend

end SharpFlow.Advice.Eliminate.GamePoly
