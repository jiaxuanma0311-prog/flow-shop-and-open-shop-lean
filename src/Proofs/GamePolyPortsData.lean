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
variable {J K U S : Type} [DecidableEq J] [DecidableEq K] [DecidableEq S]
    [Fintype J] [Fintype K] [Fintype S] [Nonempty U]
    {d l c : ℕ} {input : U ↪ (Fin (d+1) → Bool)} {bits : S ↪ (Option K → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)}
    {g : (J → U) → Option S} (B : Raw.Gate l input code g)
    (j : Work.Index J) (k : Work.Index K) (Y : Work.Index S) (V : Work.Index U)
    (good : ∃ cap, Raw.Codes input cap)

theorem protect_pin {A : Type} [Fintype A] [DecidableEq A] (I : Work.Index A) (i : Fin l) :
    (Build.number ((Work.Index.fin l).sum I) (.inl i)).val = i.val := by
  change idx ((Work.Index.fin l).sum I) (.inl i) = _
  rw [idx_inl,idx_fin]

theorem yes_index (bits : S ↪ (Option K → Bool)) :
    (Build.protect j V (Build.convert Y k.opt bits B) good).yes.val = B.yes.val := by
  simp only [Build.protect,Build.convert,Raw.pin,Raw.Recode.old,protect_pin]

theorem read_index (bits : S ↪ (Option K → Bool)) (x : J) (i : Fin (d+1)) :
    ((Build.protect j V (Build.convert Y k.opt bits B) good).read x i).val =
      (B.read x i).val := by
  simp only [Build.protect,Build.convert,Function.comp_apply,Raw.pin,Raw.Recode.old,protect_pin]

theorem write_index (bits : S ↪ (Option K → Bool)) (y : K) :
    ((Build.protect j V (Build.convert Y k.opt bits B) good).write (some y)).val =
      l + (idx k y + 1 + 1) := by
  simp only [Build.protect,Build.convert,Function.comp_apply,Raw.pin,Raw.Recode.answer,protect_pin]
  change idx ((Work.Index.fin l).sum
    ((k.opt).opt.sum ((Work.Index.fin (c+1)).sum (Y.prod (Work.Index.fin (c+2))))))
    (.inr (.inl (some (some y)))) = _
  rw [idx_inr,idx_inl,Rank.present,Rank.present,Work.Index.size,Fintype.card_fin]

end Extend

end SharpFlow.Advice.Eliminate.GamePoly
