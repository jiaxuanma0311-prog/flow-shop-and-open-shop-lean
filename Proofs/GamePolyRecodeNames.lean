import GamePolyRecodeData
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


def tapeOrder (l c : ℕ) (Y : Work.Index S) (V : Work.Index K) : Work.Index (Tape l c S K) :=
  (Work.Index.fin l).sum (V.opt.sum ((Work.Index.fin (c+1)).sum (Y.prod (Work.Index.fin (c+2)))))

def names (l c : ℕ) (Y : Work.Index S) (V : Work.Index K) : Tape l c S K → W :=
  addr (tapeOrder l c Y V)

def letter (V : Work.Index K) (enc : S ↪ (K → Bool))
    (code : S ↪ (Fin (c+1) → Bool)) (s : S) : W :=
  .pair (tab (Work.Index.fin _) (fun i => .bit (code s i)))
    (tab V (fun j => .bit (enc s j)))

def src := config l (tab (Work.Index.fin _) fun i => .nat (B.write i).val)
  (tab Y (letter V enc code)) (ids V.items.length) G

local notation "p₀" => src Y V enc B G
local notation "e₀" => names l c Y V

omit [DecidableEq S] [DecidableEq K] in
theorem cols_ok : cols p₀ = ids (c+1) := by
  simp only [cols,src,config,writes,pref,suff,tab_list,List.length_map,Work.Index.fin,
    List.length_finRange]

theorem letters_ok : letters p₀ = tab Y (addr Y) := by
  simp only [letters,src,config,symbols,pref,suff,tab_list,List.length_map,ids_addr]

omit [DecidableEq S] in
theorem keys_ok : keys p₀ = tab V (addr V) := ids_addr V

omit [DecidableEq S] [DecidableEq K] in
theorem write_ok (i : Fin (c+1)) :
    Slots.get (writes p₀) (.nat i.val) = .nat (B.write i).val :=
  get_fin (fun j => .nat (B.write j).val) i

theorem old_ok (l c : ℕ) (Y : Work.Index S) (V : Work.Index K) (i : Fin l) :
    names l c Y V (old i) = .nat i.val := by
  simp only [names,addr,tapeOrder,old,idx_inl,idx_fin]

theorem nil_ok : base p₀ = e₀ nil := by
  simp only [base,src,config,pref,names,addr,tapeOrder,nil,idx_inr,idx_inl,Rank.absent,
    Nat.add_zero]
  simp [Work.Index.fin]

theorem ans_ok (j : K) : ans p₀ (addr V j) = e₀ (answer j) := by
  simp only [ans,base,src,config,pref,names,addr,tapeOrder,answer,idx_inr,idx_inl,
    Rank.present,W.num]
  simp [Work.Index.fin]

theorem neg_ok (i : Fin (c+1)) : neg p₀ (.nat i.val) = e₀ (Raw.Recode.reverse i) := by
  simp only [neg,base,keys,src,config,pref,suff,names,addr,tapeOrder,Raw.Recode.reverse,
    idx_inr,idx_inl,idx_fin,W.num,ids_length]
  simp only [Work.Index.opt,Work.Index.fin,List.length_cons,List.length_map,List.length_finRange]

theorem equ_ok (s : S) (i : Fin (c+2)) : equ p₀ (addr Y s) (.nat i.val) = e₀ (equal s i) := by
  simp only [equ,base,keys,writes,src,config,pref,suff,names,addr,tapeOrder,equal,
    idx_inr,Rank.prod,idx_fin,W.num,ids_length,tab_list,List.length_map]
  simp only [Work.Index.opt,Work.Index.fin,List.length_cons,List.length_map,List.length_finRange]

theorem last_ok (s : S) : lastEq p₀ (addr Y s) = e₀ (equal s (Fin.last _)) := by
  rw [lastEq,←equ_ok Y V enc B G s (Fin.last _)]
  simp only [src,writes,config,pref,suff,tab_list,List.length_map,Work.Index.fin,
    List.length_finRange,Fin.val_last]

theorem choose_ok (s : S) (i : Fin (c+1)) :
    choose p₀ (addr Y s) (.nat i.val) = e₀ (Raw.Recode.selected B s i) := by
  have y : Slots.get (symbols p₀) (addr Y s) = letter V enc code s :=
    get_tab Y (letter V enc code) s
  rw [choose,y,letter,pref,get_fin,write_ok,neg_ok,Raw.Recode.selected]
  cases code s i <;> simp only [W.ok,Bool.false_eq_true,if_false,if_true,old_ok]

theorem finish_ok (s : S) (j : K) :
    finish p₀ (addr Y s) (addr V j) =
      e₀ (if enc s j then equal s (Fin.last _) else nil) := by
  have y : Slots.get (symbols p₀) (addr Y s) = letter V enc code s :=
    get_tab Y (letter V enc code) s
  rw [finish,y,letter,suff,get_tab,last_ok,nil_ok]
  cases enc s j <;> rfl

end RecodeStep
end SharpFlow.Advice.Eliminate.GamePoly

