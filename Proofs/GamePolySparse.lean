import GamePolyOffset
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence
namespace Sparse
variable {L : Class} {m : Native L} {A B : Type}

def roll (l : W) (f : W → W) := seq (l.list.flatMap fun x => (f x).list)
def unit (x : W) := seq [x]
def guardW (p a : W) := if p.ok then a else W.nil
def covers (w : W) (f : A → W) : Prop := ∀ y, y ∈ w.list ↔ ∃ x, y = f x

theorem roll_poly {a b : W → W} (h : m.poly a) (k : m.poly b) :
    m.poly (fun w => roll (a w) fun x => b (.pair w x)) := by
  have u := m.flatten (m.map h k)
  simp only [list_seq,List.flatMap_map] at u
  exact u

theorem unit_poly {a : W → W} (h : m.poly a) :
    m.poly (fun w => unit (a w)) := m.pair h (m.const .nil)

theorem guard_poly {a b : W → W} (h : m.poly a) (k : m.poly b) :
    m.poly (fun w => guardW (a w) (b w)) := m.branch h k (m.const .nil)

theorem roll_ok {w : W} {f : A → W} (h : covers w f) (k : W → W) (t : W) :
    t ∈ (roll w k).list ↔ ∃ x, t ∈ (k (f x)).list := by
  unfold covers at h
  simp only [roll,list_seq,List.mem_flatMap,h]
  exact ⟨by rintro ⟨_,⟨x,rfl⟩,ht⟩;exact ⟨x,ht⟩,by rintro ⟨x,ht⟩;exact ⟨_,⟨x,rfl⟩,ht⟩⟩

theorem tab_covers (I : Work.Index A) (f : A → W) : covers (tab I f) f := by
  intro y
  simp only [tab_list,List.mem_map,I.covers,true_and]
  exact ⟨fun ⟨x,h⟩ => ⟨x,h.symm⟩,fun ⟨x,h⟩ => ⟨x,h.symm⟩⟩

theorem fin_covers (n : ℕ) : covers (ids n) (fun i : Fin n => .nat i.val) := by
  intro y
  simp only [ids_list,List.mem_map,List.mem_range]
  exact ⟨fun ⟨i,h,p⟩ => ⟨⟨i,h⟩,p.symm⟩,fun ⟨i,h⟩ => ⟨i.val,i.isLt,h.symm⟩⟩

@[simp] theorem unit_ok (x t : W) : t ∈ (unit x).list ↔ t = x := by simp [unit]

@[simp] theorem guard_ok (p a t : W) :
    t ∈ (guardW p a).list ↔ p.ok = true ∧ t ∈ a.list := by
  cases h : p.ok <;> simp [guardW,h,W.list]

@[simp] theorem concat_ok (x y t : W) :
    t ∈ (concat x y).list ↔ t ∈ x.list ∨ t ∈ y.list := by simp [concat]

def tri (x y z : W) := W.pair x (.pair y z)
def nets (a b c d e : W) := W.pair a (.pair b (.pair c (.pair d e)))
def band (s : W) := s.fst
def inv (s : W) := s.snd.fst
def copy (s : W) := s.snd.snd.fst
def one (s : W) := s.snd.snd.snd.fst
def zero (s : W) := s.snd.snd.snd.snd

structure Lists (g : FlowShop.Game.Projection.Net A) (e : A → W) (s : W) : Prop where
  band : ∀ t, t ∈ s.fst.list ↔ ∃ x y z, g.band x y z ∧ t = tri (e x) (e y) (e z)
  inv : ∀ t, t ∈ s.snd.fst.list ↔ ∃ x y, g.bnot x y ∧ t = W.pair (e x) (e y)
  copy : ∀ t, t ∈ s.snd.snd.fst.list ↔ ∃ x y, g.copy x y ∧ t = W.pair (e x) (e y)
  one : ∀ t, t ∈ s.snd.snd.snd.fst.list ↔ ∃ x, g.one x ∧ t = e x
  zero : ∀ t, t ∈ s.snd.snd.snd.snd.list ↔ ∃ x, g.zero x ∧ t = e x

def dense (xs s : W) :=
  nets
    (seq (xs.list.map fun x => seq (xs.list.map fun y => seq (xs.list.map fun z =>
      .bit (decide (tri x y z ∈ (band s).list))))))
    (seq (xs.list.map fun x => seq (xs.list.map fun y => .bit (decide (W.pair x y ∈ (inv s).list)))))
    (seq (xs.list.map fun x => seq (xs.list.map fun y => .bit (decide (W.pair x y ∈ (copy s).list)))))
    (seq (xs.list.map fun x => .bit (decide (x ∈ (one s).list))))
    (seq (xs.list.map fun x => .bit (decide (x ∈ (zero s).list))))

theorem dense_poly {a b : W → W} (h : m.poly a) (k : m.poly b) :
    m.poly (fun w => dense (a w) (b w)) := by
  have x := m.right m.identity
  have y := pre x
  have z := pre y
  have r := m.right k
  have t := m.right r
  have u := m.right t
  exact m.pair (m.map h (m.map (pre h) (m.map (pre (pre h))
      (m.mem (m.pair z (m.pair y x)) (pre (pre (pre (m.left k))))))))
    (m.pair (m.map h (m.map (pre h) (m.mem (m.pair y x) (pre (pre (m.left r))))))
      (m.pair (m.map h (m.map (pre h) (m.mem (m.pair y x) (pre (pre (m.left t))))))
        (m.pair (m.map h (m.mem x (pre (m.left u)))) (m.map h (m.mem x (pre (m.right u)))))))

theorem dense_ok {g : FlowShop.Game.Projection.Net A} (I : Work.Index A) (mask : Build.Mask g) {f : A → W}
    (inj : Function.Injective f) {s : W} (ok : Lists g f s) :
    dense (tab I f) s = gateTable I mask := by
  have h (x y : A) : f x = f y ↔ x = y := inj.eq_iff
  unfold dense gateTable nets
  simp only [band,inv,copy,one,zero,tab, list_seq,List.map_map,Function.comp_def]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro x _
    congr 1
    apply List.map_congr_left
    intro y _
    congr 1
    apply List.map_congr_left
    intro z _
    exact congrArg W.bit (Bool.eq_iff_iff.mpr (by simp [ok.band,tri,h]))
  · congr 1
    · congr 1
      apply List.map_congr_left
      intro x _
      congr 1
      apply List.map_congr_left
      intro y _
      exact congrArg W.bit (Bool.eq_iff_iff.mpr (by simp [ok.inv,h]))
    · congr 1
      · congr 1
        apply List.map_congr_left
        intro x _
        congr 1
        apply List.map_congr_left
        intro y _
        exact congrArg W.bit (Bool.eq_iff_iff.mpr (by simp [ok.copy,h]))
      · congr 1
        · congr 1
          apply List.map_congr_left
          intro x _
          exact congrArg W.bit (Bool.eq_iff_iff.mpr (by simp [ok.one,h]))
        · congr 1
          apply List.map_congr_left
          intro x _
          exact congrArg W.bit (Bool.eq_iff_iff.mpr (by simp [ok.zero,h]))

end Sparse

end SharpFlow.Advice.Eliminate.GamePoly
