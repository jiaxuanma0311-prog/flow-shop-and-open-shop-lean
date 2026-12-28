import GamePolyProfiles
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
  {Y : Type} [DecidableEq Y] [Fintype Y] [DecidableEq r.J]
  (j : Work.Index r.J) (b : Work.Index Y)

set_option quotPrecheck false
local notation "U" => Work.Index.layout l r.d j b
local notation "C" => Work.Index.cells (r:=r) j U
local notation "w" => dims r l j b

theorem machine_ok (hu : 16 ≤ u) (B : Check r (Chip.Layout l r.J Y r.d) Y)
    (digit : ∀ x i t, B.digit x i t = Chip.field x i t)
    (e : M.E) (ρ : r.R) {g : W} (h : Lists (B.net e ρ) (addr U) g) :
    Lists (B.machineDirect hu e ρ) (addr C) (machine w g) := by
  have hp := warp_ok h (f:=pin) (b:=fun i => addr C (Check.pin i)) (pin_ok r j b)
  have ha : covers (span w) (fun x : r.J × ZMod r.q => W.pair (addr j x.1) (.nat x.2.val)) :=
    pair_cover (index_cover j) (field_cover r.q)
  have hz : addr C none = .nat 0 := by simp only [addr,Work.Index.cells,Rank.absent]
  have hr := runs_ok r (l:=l) j b
  have hf : covers (cross (runs w) (field w))
      (fun t : Run r × ZMod r.q => W.pair (rep r j t.1) (.nat t.2.val)) :=
    pair_cover hr (field_cover r.q)
  constructor <;> intro z <;> simp only [machine,nets,pref,suff,concat_ok,unit_ok,hp.band,hp.inv,
    hp.copy,hp.one,hp.zero,Check.machineDirect,digit]
  · rw [image_ok hr,image_ok hf]
    constructor
    · rintro (⟨x,y,t,p,rfl⟩|(⟨⟨⟨x,k⟩,i,s,t⟩,rfl⟩|⟨⟨⟨⟨x,k⟩,i,s,t⟩,v⟩,rfl⟩))
      · exact ⟨_,_,_,.inl ⟨x,y,t,p,rfl,rfl,rfl⟩,rfl⟩
      · exact ⟨_,_,_,.inr (.inl ⟨x,k,i,s,t,rfl,rfl,rfl⟩),rise_eq r j b x k i s t⟩
      · exact ⟨_,_,_,.inr (.inr ⟨x,k,i,s,t,v,rfl,rfl,rfl⟩),fall_eq r j b hu x k i s t v⟩
    · rintro ⟨_,_,_,(⟨x,y,t,p,rfl,rfl,rfl⟩|(⟨x,k,i,s,t,rfl,rfl,rfl⟩|⟨x,k,i,s,t,v,rfl,rfl,rfl⟩)),rfl⟩
      · exact .inl ⟨x,y,t,p,rfl⟩
      · exact .inr (.inl ⟨((x,k),i,s,t),(rise_eq r j b x k i s t).symm⟩)
      · exact .inr (.inr ⟨(((x,k),i,s,t),v),(fall_eq r j b hu x k i s t v).symm⟩)
  · constructor
    · rintro ⟨x,y,p,rfl⟩;exact ⟨_,_,⟨x,y,p,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,_,⟨x,y,p,rfl,rfl⟩,rfl⟩;exact ⟨x,y,p,rfl⟩
  · constructor
    · rintro ⟨x,y,p,rfl⟩;exact ⟨_,_,⟨x,y,p,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,_,⟨x,y,p,rfl,rfl⟩,rfl⟩;exact ⟨x,y,p,rfl⟩
  · rw [image_ok ha]
    constructor
    · rintro (⟨x,p,rfl⟩|⟨⟨x,k⟩,rfl⟩)
      · exact ⟨_,.inl ⟨x,p,rfl⟩,rfl⟩
      · exact ⟨_,.inr ⟨x,k,rfl⟩,active_eq r j b x k⟩
    · rintro ⟨_,(⟨x,p,rfl⟩|⟨x,k,rfl⟩),rfl⟩
      · exact .inl ⟨x,p,rfl⟩
      · exact .inr ⟨(x,k),(active_eq r j b x k).symm⟩
  · constructor
    · rintro (⟨x,p,rfl⟩|rfl)
      · exact ⟨_,.inl ⟨x,p,rfl⟩,rfl⟩
      · exact ⟨_,.inr rfl,hz.symm⟩
    · rintro ⟨_,(⟨x,p,rfl⟩|rfl),rfl⟩
      · exact .inl ⟨x,p,rfl⟩
      · exact .inr hz

end Stepper

end SharpFlow.Advice.Eliminate.GamePoly
