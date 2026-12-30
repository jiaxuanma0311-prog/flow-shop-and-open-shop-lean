import GamePolyGuardData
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

def tapeOrder (l d : ℕ) (Q : Work.Index J) : Work.Index (Raw.Wires l J d) :=
  (Work.Index.fin l).sum (Q.prod ((Work.Index.fin (d+1)).sum (Work.Index.fin (d+2))))

def names (l d : ℕ) (Q : Work.Index J) : Raw.Wires l J d → W := addr (tapeOrder l d Q)

def ins := tab Q (fun j => tab (Work.Index.fin (d+1)) fun i => .nat (B.read j i).val)
def src := config l (ins Q B) (tab (Work.Index.fin _) (fun i => .bit (t i))) G

local notation "p₀" => src Q B t G
local notation "e₀" => names l d Q

theorem rows_ok : rows p₀ = tab Q (addr Q) := by
  simp only [rows,src,config,links,ins,pref,suff,tab_list,List.length_map,ids_addr]

omit [DecidableEq J] in
theorem cols_ok : cols p₀ = ids (d+1) := by
  simp only [cols,src,config,cap,pref,suff,tab_list,List.length_map,Work.Index.fin,
    List.length_finRange]

theorem pin_ok (l d : ℕ) (Q : Work.Index J) (i : Fin l) :
    names l d Q (Raw.pin i) = .nat i.val := by
  simp only [names,addr,tapeOrder,Raw.pin,idx_inl,idx_fin]

theorem back_ok (j : J) (i : Fin (d+1)) :
    back p₀ (addr Q j) (.nat i.val) = e₀ (Raw.inv j i) := by
  simp only [back,addr0,cap,src,config,pref,suff,names,addr,tapeOrder,Raw.inv,
    idx_inr,Rank.prod,idx_inl,idx_fin,W.num,tab_list,List.length_map]
  simp only [Work.Index.sum,Work.Index.fin,List.length_map,List.length_append,
    List.length_finRange]

theorem pos_ok (j : J) (i : Fin (d+2)) :
    pos p₀ (addr Q j) (.nat i.val) = e₀ (Raw.pos j i) := by
  simp only [pos,addr0,cap,src,config,pref,suff,names,addr,tapeOrder,Raw.pos,
    idx_inr,Rank.prod,idx_fin,W.num,tab_list,List.length_map]
  simp only [Work.Index.sum,Work.Index.fin,List.length_map,List.length_append,
    List.length_finRange]

theorem source_ok (j : J) (i : Fin (d+1)) :
    source p₀ (addr Q j) (.nat i.val) = .nat (B.read j i).val := by
  have h : links p₀ = ins Q B := rfl
  rw [source,h,ins,get_tab,RecodeStep.get_fin]

omit [DecidableEq J] in
theorem cap_ok (i : Fin (d+1)) :
    Slots.get (cap p₀) (.nat i.val) = .bit (t i) :=
  RecodeStep.get_fin (fun j => .bit (t j)) i

theorem choice_ok (j : J) (i : Fin (d+1)) :
    choice p₀ (addr Q j) (.nat i.val) = e₀ (Raw.chooseBit B t j i) := by
  rw [choice,cap_ok,source_ok,back_ok,Raw.chooseBit]
  cases t i <;> simp only [W.ok,Bool.false_eq_true,if_false,if_true,pin_ok]


end GuardStep
end SharpFlow.Advice.Eliminate.GamePoly

