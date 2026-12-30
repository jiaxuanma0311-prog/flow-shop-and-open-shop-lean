import GamePolyStepList
import GamePolyStepOk
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence Sparse
namespace Sparse
variable {X Y : Type} {x y : W} {f : X → W} {g : Y → W}

theorem pair_cover (a : covers x f) (b : covers y g) :
    covers (cross x y) (fun t : X × Y => W.pair (f t.1) (g t.2)) := by
  unfold covers at *
  intro t
  simp only [cross,list_seq,List.mem_flatMap,List.mem_map,a,b]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem image_ok (a : covers x f) (k : W → W) (t : W) :
    t ∈ (seq (x.list.map k)).list ↔ ∃ i, t = k (f i) := by
  unfold covers at a
  simp only [list_seq,List.mem_map,a]
  exact ⟨by rintro ⟨_,⟨i,rfl⟩,e⟩; exact ⟨i,e.symm⟩,
    by rintro ⟨i,h⟩; exact ⟨_,⟨i,rfl⟩,h.symm⟩⟩

theorem index_cover [DecidableEq X] (I : Work.Index X) :
    covers (ids I.items.length) (addr I) := by rw [ids_addr]; exact tab_covers _ _

theorem field_cover (q : ℕ) [NeZero q] :
    covers (ids q) (fun k : ZMod q => .nat k.val) := by
  have h := index_cover (Work.Index.field q)
  simp only [Work.Index.size,ZMod.card,addr,Weights.field_val] at h
  have e : addr (Work.Index.field q) = (fun k => W.nat k.val) := funext (fun k =>
    congrArg W.nat (Weights.field_val k))
  rw [e] at h
  exact h

end Sparse
namespace Stepper
variable {M : Bundle} {u a h l : ℕ} (r : M.Input u a h)
  {Y : Type} [DecidableEq Y] [DecidableEq r.J]
  (j : Work.Index r.J) (b : Work.Index Y)

set_option quotPrecheck false
local notation "C" => Work.Index.cells (r:=r) j (Work.Index.layout l r.d j b)
local notation "w" => dims r l j b

abbrev Run (r : M.Input u a h) :=
  (r.J × ZMod r.q) × Fin (r.d+1) × ZMod r.q × ZMod r.q

def rep (v : Run r) :=
  W.pair (W.pair (addr j v.1.1) (.nat v.1.2.val))
    (W.pair (.nat v.2.1.val) (.pair (.nat v.2.2.1.val) (.nat v.2.2.2.val)))

omit [DecidableEq Y] in
theorem runs_ok : covers (runs w) (rep r j) :=
  pair_cover (pair_cover (index_cover j) (field_cover r.q))
    (pair_cover (fin_covers (r.d+1)) (pair_cover (field_cover r.q) (field_cover r.q)))

variable [Fintype Y]

theorem rise_eq (x : r.J) (k : ZMod r.q) (i : Fin (r.d+1)) (s t : ZMod r.q) :
    rise w (rep r j ((x,k),i,s,t)) =
      tri (addr C (Check.state x k i.castSucc s)) (addr C (Check.pin (Chip.field x i t)))
        (addr C (Check.hit x k i s t)) := by
  unfold rise
  exact congrArg₂ (fun y z => tri y (pin (yes w (addr j x) (.nat i.val) (.nat t.val))) z)
    (phase_ok r j b x k i.castSucc s) (hit_ok r j b x k i s t) |>.trans
    (congrArg (fun y => tri _ y _) ((congrArg pin (yes_ok r j b x i t)).trans (pin_ok r j b _)))

omit [Fintype Y] in
theorem fall_eq (hu : 16 ≤ u) (x : r.J) (k : ZMod r.q)
    (i : Fin (r.d+1)) (s t v : ZMod r.q) :
    fall w (rep r j ((x,k),i,s,t)) (.nat v.val) =
      tri (addr C (Check.hit x k i s t)) (addr C (Check.state x k i.succ v))
        (addr C (if v = s + t * r.direct hu i k then Check.hit x k i s t else none)) := by
  simp only [fall,rep,pref,suff,hit_ok r j b x k i s t,value_ok r j b hu k i s t,W.nat.injEq,
    (ZMod.val_injective r.q).eq_iff,apply_ite (addr C)]
  have z : addr C none = .nat 0 := by simp only [addr,Work.Index.cells,Rank.absent]
  rw [z]
  exact congrArg (fun y => tri _ y _) (phase_ok r j b x k i.succ v)

omit [Fintype Y] in
theorem active_eq (x : r.J) (k : ZMod r.q) :
    activate w (.pair (addr j x) (.nat k.val)) = addr C (Check.state x k 0 0) := by
  have g := phase_ok r (l:=l) j b x k 0 0
  rw [ZMod.val_zero] at g
  exact g

end Stepper

end SharpFlow.Advice.Eliminate.GamePoly
