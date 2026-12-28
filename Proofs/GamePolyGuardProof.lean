import GamePolyGuardNames
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8500

open UniformWork Build Slots Incidence Sparse
namespace GuardStep
variable {L : Class} {m : Native L}

variable {l d : ℕ} {J S K U : Type}
    {input : U ↪ (Fin (d+1) → Bool)}
    {bits : S ↪ (K → Bool)} {g : (J → U) → Option S}
    [DecidableEq J] (Q : Work.Index J) (B : Raw.Gate l input bits g)
    (t : Fin (d+1) → Bool) (G : W)

local notation "p₀" => src Q B t G
local notation "e₀" => names l d Q

theorem tests_ok (u : W) :
    u ∈ (tests p₀).list ↔ ∃ j, ∃ i : Fin (d+1),
      u = tri (e₀ (Raw.pos j i.castSucc)) (e₀ (Raw.chooseBit B t j i))
        (e₀ (Raw.pos j i.succ)) := by
  simp only [tests,rows_ok,cols_ok,roll_ok (tab_covers Q (addr Q)),
    roll_ok (fin_covers (d+1)),unit_ok,choice_ok]
  refine exists_congr fun j => exists_congr fun i => ?_
  rw [←pos_ok Q B t G j i.castSucc,←pos_ok Q B t G j i.succ]
  rfl

theorem flips_ok (u : W) :
    u ∈ (flips p₀).list ↔ ∃ j, ∃ i : Fin (d+1),
      u = W.pair (e₀ (Raw.pin (B.read j i))) (e₀ (Raw.inv j i)) := by
  simp only [flips,rows_ok,cols_ok,roll_ok (tab_covers Q (addr Q)),
    roll_ok (fin_covers (d+1)),unit_ok,source_ok,back_ok,pin_ok]

theorem keep_ok (u : W) :
    u ∈ (keep p₀).list ↔ ∃ j, ∃ i : Fin (d+1),
      t i = false ∧ u = W.pair (e₀ (Raw.pos j i.castSucc)) (e₀ (Raw.pos j i.succ)) := by
  have test (b : Bool) (a : W) :
      u ∈ (if (W.bit b).ok then W.nil else unit a).list ↔ b = false ∧ u = a := by
    cases b <;> simp [W.ok,W.list]
  simp only [keep,rows_ok,cols_ok,roll_ok (tab_covers Q (addr Q)),
    roll_ok (fin_covers (d+1)),cap_ok,test]
  refine exists_congr fun j => exists_congr fun i => ?_
  rw [←pos_ok Q B t G j i.castSucc,←pos_ok Q B t G j i.succ]
  rfl

theorem starts_ok (u : W) :
    u ∈ (starts p₀).list ↔ ∃ j, u = e₀ (Raw.pos j 0) := by
  simp only [starts,rows_ok,roll_ok (tab_covers Q (addr Q)),unit_ok]
  refine exists_congr fun j => ?_
  rw [←pos_ok Q B t G j 0]
  rfl

theorem augment_ok (h : Lists B.net (fun i => W.nat i.val) G) :
    Lists (Raw.guard B t) e₀ (augment p₀) := by
  have e : saved p₀ = G := rfl
  constructor <;> intro u <;>
    simp only [augment,nets,pref,suff,e,band,inv,copy,one,zero,concat_ok,
      tests_ok,flips_ok,keep_ok,starts_ok,h.band,h.inv,h.copy,h.one,h.zero]
  · constructor
    · rintro (⟨x,y,z,a,b⟩ | ⟨j,i,tg⟩)
      · exact ⟨_,_,_,.inl ⟨x,y,z,a,rfl,rfl,rfl⟩,by simpa only [pin_ok] using b⟩
      · exact ⟨_,_,_,.inr ⟨j,i,rfl,rfl,rfl⟩,tg⟩
    · rintro ⟨_,_,_,(⟨x,y,z,a,rfl,rfl,rfl⟩ | ⟨j,i,rfl,rfl,rfl⟩),tg⟩
      · exact .inl ⟨x,y,z,a,by simpa only [pin_ok] using tg⟩
      · exact .inr ⟨j,i,tg⟩
  · constructor
    · rintro (⟨x,y,a,b⟩ | ⟨j,i,tg⟩)
      · exact ⟨_,_,.inl ⟨x,y,a,rfl,rfl⟩,by simpa only [pin_ok] using b⟩
      · exact ⟨_,_,.inr ⟨j,i,rfl,rfl⟩,tg⟩
    · rintro ⟨_,_,(⟨x,y,a,rfl,rfl⟩ | ⟨j,i,rfl,rfl⟩),tg⟩
      · exact .inl ⟨x,y,a,by simpa only [pin_ok] using tg⟩
      · exact .inr ⟨j,i,tg⟩
  · constructor
    · rintro (⟨x,y,a,b⟩ | ⟨j,i,hi,tg⟩)
      · exact ⟨_,_,.inl ⟨x,y,a,rfl,rfl⟩,by simpa only [pin_ok] using b⟩
      · exact ⟨_,_,.inr ⟨j,i,hi,rfl,rfl⟩,tg⟩
    · rintro ⟨_,_,(⟨x,y,a,rfl,rfl⟩ | ⟨j,i,hi,rfl,rfl⟩),tg⟩
      · exact .inl ⟨x,y,a,by simpa only [pin_ok] using tg⟩
      · exact .inr ⟨j,i,hi,tg⟩
  · constructor
    · rintro (⟨x,a,b⟩ | ⟨j,tg⟩)
      · exact ⟨_,.inl ⟨x,a,rfl⟩,by simpa only [pin_ok] using b⟩
      · exact ⟨_,.inr ⟨j,rfl⟩,tg⟩
    · rintro ⟨_,(⟨x,a,rfl⟩ | ⟨j,rfl⟩),tg⟩
      · exact .inl ⟨x,a,by simpa only [pin_ok] using tg⟩
      · exact .inr ⟨j,tg⟩
  · constructor
    · rintro ⟨x,a,b⟩
      exact ⟨_,⟨x,a,rfl⟩,by simpa only [pin_ok] using b⟩
    · rintro ⟨_,⟨x,a,rfl⟩,tg⟩
      exact ⟨x,a,by simpa only [pin_ok] using tg⟩

theorem protect_ok [Fintype J] [Nonempty U] (V : Work.Index U) (covered : ∃ w, Raw.Codes input w)
    (h : Lists B.net (fun i => W.nat i.val) G) :
    Lists (Build.protect Q V B covered).net (fun i => W.nat i.val)
      (augment (src Q B (Build.limit V input) G)) :=
  RecodeStep.renumber (number (tapeOrder l d Q)) (Raw.guard B (Build.limit V input))
    (fun i => W.nat i.val) (augment_ok Q B _ G h)

#print axioms protect_ok


end GuardStep
end SharpFlow.Advice.Eliminate.GamePoly

