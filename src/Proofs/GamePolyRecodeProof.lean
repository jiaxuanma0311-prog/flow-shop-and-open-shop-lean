import GamePolyRecodeNames
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8500

open UniformWork Build Slots Incidence Sparse
namespace RecodeStep
variable {L : Class} {m : Native L}

open Raw.Recode
variable {l c d : ℕ} {J S K U : Type}
    {input : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)} {g : (J → U) → Option S}
    [DecidableEq S] [DecidableEq K]
    (Y : Work.Index S) (V : Work.Index K) (enc : S ↪ (K → Bool))
    (B : Raw.Gate l input code g) (G : W)

local notation "p₀" => src Y V enc B G
local notation "e₀" => names l c Y V

theorem tests_ok (t : W) :
    t ∈ (tests p₀).list ↔ ∃ s, ∃ i : Fin (c+1),
      t = tri (e₀ (equal s i.castSucc)) (e₀ (Raw.Recode.selected B s i))
        (e₀ (equal s i.succ)) := by
  simp only [tests,letters_ok,cols_ok,roll_ok (tab_covers Y (addr Y)),
    roll_ok (fin_covers (c+1)),unit_ok,choose_ok]
  refine exists_congr fun s => exists_congr fun i => ?_
  rw [←equ_ok Y V enc B G s i.castSucc,←equ_ok Y V enc B G s i.succ]
  rfl

theorem outputs_ok (t : W) :
    t ∈ (outputs p₀).list ↔ ∃ s j,
      t = tri (e₀ (equal s (Fin.last _))) (e₀ (answer j))
        (e₀ (if enc s j then equal s (Fin.last _) else nil)) := by
  simp only [outputs,letters_ok,keys_ok,roll_ok (tab_covers Y (addr Y)),
    roll_ok (tab_covers V (addr V)),unit_ok,last_ok,ans_ok,finish_ok]

theorem flips_ok (t : W) :
    t ∈ (flips p₀).list ↔ ∃ i : Fin (c+1),
      t = W.pair (e₀ (old (B.write i))) (e₀ (Raw.Recode.reverse i)) := by
  simp only [flips,cols_ok,roll_ok (fin_covers (c+1)),unit_ok,write_ok,neg_ok,old_ok]

theorem starts_ok (t : W) :
    t ∈ (starts p₀).list ↔ ∃ s, t = e₀ (equal s 0) := by
  simp only [starts,letters_ok,roll_ok (tab_covers Y (addr Y)),unit_ok]
  refine exists_congr fun s => ?_
  rw [←equ_ok Y V enc B G s 0]
  rfl

theorem augment_ok (h : Lists B.net (fun i => W.nat i.val) G) :
    Lists (Raw.Recode.net enc B) e₀ (augment p₀) := by
  have e : saved p₀ = G := rfl
  constructor <;> intro t <;>
    simp only [augment,nets,pref,suff,e,band,inv,copy,one,zero,concat_ok,
      tests_ok,outputs_ok,flips_ok,starts_ok,unit_ok,nil_ok,h.band,h.inv,h.copy,h.one,h.zero]
  · constructor
    · rintro (⟨x,y,z,a,b⟩ | ⟨s,i,tg⟩ | ⟨s,j,tg⟩)
      · exact ⟨_,_,_,.inl ⟨x,y,z,a,rfl,rfl,rfl⟩,by simpa only [old_ok] using b⟩
      · exact ⟨_,_,_,.inr (.inl ⟨s,i,rfl,rfl,rfl⟩),tg⟩
      · exact ⟨_,_,_,.inr (.inr ⟨s,j,rfl,rfl,rfl⟩),tg⟩
    · rintro ⟨_,_,_,(⟨x,y,z,a,rfl,rfl,rfl⟩ | ⟨s,i,rfl,rfl,rfl⟩ | ⟨s,j,rfl,rfl,rfl⟩),tg⟩
      · exact .inl ⟨x,y,z,a,by simpa only [old_ok] using tg⟩
      · exact .inr (.inl ⟨s,i,tg⟩)
      · exact .inr (.inr ⟨s,j,tg⟩)
  · constructor
    · rintro (⟨x,y,a,b⟩ | ⟨i,tg⟩)
      · exact ⟨_,_,.inl ⟨x,y,a,rfl,rfl⟩,by simpa only [old_ok] using b⟩
      · exact ⟨_,_,.inr ⟨i,rfl,rfl⟩,tg⟩
    · rintro ⟨_,_,(⟨x,y,a,rfl,rfl⟩ | ⟨i,rfl,rfl⟩),tg⟩
      · exact .inl ⟨x,y,a,by simpa only [old_ok] using tg⟩
      · exact .inr ⟨i,tg⟩
  · constructor
    · rintro ⟨x,y,a,b⟩
      exact ⟨_,_,⟨x,y,a,rfl,rfl⟩,by simpa only [old_ok] using b⟩
    · rintro ⟨_,_,⟨x,y,a,rfl,rfl⟩,tg⟩
      exact ⟨x,y,a,by simpa only [old_ok] using tg⟩
  · constructor
    · rintro (⟨x,a,b⟩ | ⟨s,tg⟩)
      · exact ⟨_,.inl ⟨x,a,rfl⟩,by simpa only [old_ok] using b⟩
      · exact ⟨_,.inr ⟨s,rfl⟩,tg⟩
    · rintro ⟨_,(⟨x,a,rfl⟩ | ⟨s,rfl⟩),tg⟩
      · exact .inl ⟨x,a,by simpa only [old_ok] using tg⟩
      · exact .inr ⟨s,tg⟩
  · constructor
    · rintro (⟨x,a,b⟩ | tg)
      · exact ⟨_,.inl ⟨x,a,rfl⟩,by simpa only [old_ok] using b⟩
      · exact ⟨_,.inr rfl,tg⟩
    · rintro ⟨_,(⟨x,a,rfl⟩ | rfl),tg⟩
      · exact .inl ⟨x,a,by simpa only [old_ok] using tg⟩
      · exact .inr tg

theorem convert_ok [Fintype S] [Fintype K] (h : Lists B.net (fun i => W.nat i.val) G) :
    Lists (Build.convert Y V enc B).net (fun i => W.nat i.val) (augment p₀) :=
  renumber (number (tapeOrder l c Y V)) (Raw.Recode.net enc B) (fun i => W.nat i.val)
    (augment_ok Y V enc B G h)

#print axioms convert_ok

end RecodeStep
end SharpFlow.Advice.Eliminate.GamePoly

