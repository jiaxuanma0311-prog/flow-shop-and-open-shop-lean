import GamePolyShift
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence
namespace Sparse
variable {L : Class} {m : Native L} {A B C K D : Type}

def gather (xs : W) (f : W → W) :=
  nets (roll xs (fun y => (f y).fst)) (roll xs (fun y => (f y).snd.fst))
    (roll xs (fun y => (f y).snd.snd.fst))
    (roll xs (fun y => (f y).snd.snd.snd.fst))
    (roll xs (fun y => (f y).snd.snd.snd.snd))

def addPins (j : W) (flag : W) (wire : W → W) (s : W) :=
  nets s.fst s.snd.fst
    (concat s.snd.snd.fst (seq (j.list.map wire)))
    (concat s.snd.snd.snd.fst (unit flag)) s.snd.snd.snd.snd

def bank (edges j : W) (yes flag row : W → W) (wire addr : W → W → W) :=
  gather (seq (edges.list.filter fun y => (yes y).ok)) fun y =>
    addPins j (flag y) (wire y) (warp (addr y) (row y))

theorem gather_poly {x y : W → W} (xs : m.poly x) (f : m.poly y) :
    m.poly (fun w => gather (x w) fun q => y (.pair w q)) := by
  have k := m.right f
  have t := m.right k
  have u := m.right t
  exact m.pair (roll_poly xs (m.left f)) (m.pair (roll_poly xs (m.left k))
    (m.pair (roll_poly xs (m.left t)) (m.pair (roll_poly xs (m.left u)) (roll_poly xs (m.right u)))))

theorem addPins_poly {x y a b : W → W} (j : m.poly x) (v : m.poly y)
    (f : m.poly a) (s : m.poly b) :
    m.poly (fun w => addPins (x w) (y w) (fun q => a (.pair w q)) (b w)) := by
  have k := m.right s
  have t := m.right k
  have u := m.right t
  exact m.pair (m.left s) (m.pair (m.left k)
    (m.pair (cat_poly (m.left t) (m.map j f))
      (m.pair (cat_poly (m.left u) (unit_poly v)) (m.right u))))

theorem bank_poly {x t u v z a b : W → W}
    (edges : m.poly x) (j : m.poly t) (yes : m.poly u) (flag : m.poly v) (row : m.poly z)
    (wire : m.poly a) (addr : m.poly b) :
    m.poly (fun w => bank (x w) (t w) (fun y => u (.pair w y)) (fun y => v (.pair w y))
      (fun y => z (.pair w y)) (fun y p => a (.pair (.pair w y) p))
      (fun y p => b (.pair (.pair w y) p))) :=
  gather_poly (m.keep edges yes) (addPins_poly (pre j) flag wire (warp_poly row addr))

theorem bank_ok (B : FlowShop.Game.Projection.Net.Bank A C K D)
    {ee : A → W} {pe : K → W} {fe : C → W} {te : FlowShop.Game.Projection.Net.Bank.Tape C K D → W}
    {edges j : W} {yes flag row : W → W} {wire addr : W → W → W}
    (he : covers edges ee) (hj : covers j pe)
    (ha : ∀ i, (yes (ee i)).ok = true ↔ B.active i)
    (hf : ∀ i, flag (ee i) = te (B.loc i (B.flag i)))
    (hr : ∀ i, Lists (B.body i) fe (row (ee i)))
    (hw : ∀ i k t, t = wire (ee i) (pe k) ↔
      ∃ x, B.wire i x k ∧ t = W.pair (te (B.loc i x)) (te (FlowShop.Game.Projection.Net.Bank.shared k)))
    (hx : ∀ i x, addr (ee i) (fe x) = te (B.loc i x)) :
    Lists B.circuit te (bank edges j yes flag row wire addr) := by
  unfold covers at he hj
  let active := seq (edges.list.filter (fun y => (yes y).ok))
  have take (f : W → W) (t : W) :
      t ∈ (roll active f).list ↔ ∃ i, B.active i ∧ t ∈ (f (ee i)).list := by
    simp only [roll,active,list_seq,List.mem_flatMap,List.mem_filter,he]
    constructor
    · rintro ⟨_,⟨⟨i,rfl⟩,h⟩,q⟩;exact ⟨i,(ha i).mp h,q⟩
    · rintro ⟨i,h,q⟩;exact ⟨_,⟨⟨i,rfl⟩,(ha i).mpr h⟩,q⟩
  have w (i : A) := warp_ok (hr i) (f:=addr (ee i)) (b:=fun x => te (B.loc i x)) (hx i)
  have link (i : A) (t : W) :
      t ∈ (seq (j.list.map (wire (ee i)))).list ↔
        ∃ x k, B.wire i x k ∧ t = W.pair (te (B.loc i x)) (te (FlowShop.Game.Projection.Net.Bank.shared k)) := by
    simp only [list_seq,List.mem_map,hj]
    constructor
    · rintro ⟨_,⟨k,rfl⟩,h⟩
      obtain ⟨x,p,q⟩ := (hw i k t).mp h.symm
      exact ⟨x,k,p,q⟩
    · rintro ⟨x,k,p,q⟩
      exact ⟨_,⟨k,rfl⟩,((hw i k t).mpr ⟨x,p,q⟩).symm⟩
  constructor <;> intro t <;>
    simp only [bank,gather,nets,pref,suff] <;> rw [take] <;>
    simp only [addPins,nets,pref,suff,concat_ok,unit_ok,link,hf,
      fun i => (w i).band,fun i => (w i).inv,fun i => (w i).copy,
      fun i => (w i).one,fun i => (w i).zero,FlowShop.Game.Projection.Net.Bank.circuit]
  · constructor
    · rintro ⟨i,p,x,y,z,q,rfl⟩;exact ⟨_,_,_,⟨i,x,y,z,p,q,rfl,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,_,_,⟨i,x,y,z,p,q,rfl,rfl,rfl⟩,rfl⟩;exact ⟨i,p,x,y,z,q,rfl⟩
  · constructor
    · rintro ⟨i,p,x,y,q,rfl⟩;exact ⟨_,_,⟨i,x,y,p,q,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,_,⟨i,x,y,p,q,rfl,rfl⟩,rfl⟩;exact ⟨i,p,x,y,q,rfl⟩
  · constructor
    · rintro ⟨i,p,(⟨x,y,q,rfl⟩|⟨x,k,q,rfl⟩)⟩
      · exact ⟨_,_,.inl ⟨i,x,y,p,q,rfl,rfl⟩,rfl⟩
      · exact ⟨_,_,.inr ⟨i,x,k,p,q,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,_,(⟨i,x,y,p,q,rfl,rfl⟩|⟨i,x,k,p,q,rfl,rfl⟩),rfl⟩
      · exact ⟨i,p,.inl ⟨x,y,q,rfl⟩⟩
      · exact ⟨i,p,.inr ⟨x,k,q,rfl⟩⟩
  · constructor
    · rintro ⟨i,p,(⟨x,q,rfl⟩|rfl)⟩
      · exact ⟨_,⟨i,x,p,.inl q,rfl⟩,rfl⟩
      · exact ⟨_,⟨i,_,p,.inr rfl,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,x,p,(q|rfl),rfl⟩,rfl⟩
      · exact ⟨i,p,.inl ⟨x,q,rfl⟩⟩
      · exact ⟨i,p,.inr rfl⟩
  · constructor
    · rintro ⟨i,p,x,q,rfl⟩;exact ⟨_,⟨i,x,p,q,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,x,p,q,rfl⟩,rfl⟩;exact ⟨i,p,x,q,rfl⟩

end Sparse

end SharpFlow.Advice.Eliminate.GamePoly
