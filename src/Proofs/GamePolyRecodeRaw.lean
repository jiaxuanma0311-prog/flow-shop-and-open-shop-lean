import GamePolyShift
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

/-- Read the supplied dense raw mask at all addresses. Every emitted
    tuple has the indicated arity; no truth test is treated as an oracle. -/
def gather1 (xs g : W) := roll xs fun x => guardW (Slots.get g x) (unit x)
def gather2 (xs g : W) := roll xs fun x => roll xs fun y =>
  guardW (Slots.get (Slots.get g x) y) (unit (.pair x y))
def gather3 (xs g : W) := roll xs fun x => roll xs fun y => roll xs fun z =>
  guardW (Slots.get (Slots.get (Slots.get g x) y) z) (unit (tri x y z))

def table (g : W) :=
  let xs := ids g.fst.list.length
  nets (gather3 xs (band g)) (gather2 xs (inv g)) (gather2 xs (copy g))
    (gather1 xs (one g)) (gather1 xs (zero g))

theorem table_poly (m : Native L) : m.poly table := by
  have x := m.right m.identity
  have y := pre x
  have z := pre y
  have l := ids_poly (m.left m.identity)
  have one {f : W → W} (hf : m.poly f) : m.poly (fun s => gather1 (ids s.fst.list.length) (f s)) :=
    roll_poly l (guard_poly (get_poly (pre hf) x) (unit_poly x))
  have two {f : W → W} (hf : m.poly f) : m.poly (fun s => gather2 (ids s.fst.list.length) (f s)) :=
    roll_poly l (roll_poly (pre l) (guard_poly (get_poly (get_poly (pre (pre hf)) y) x)
      (unit_poly (m.pair y x))))
  have t := pre (pre (pre (m.left m.identity)))
  have three := roll_poly l (roll_poly (pre l) (roll_poly (pre (pre l))
    (guard_poly (get_poly (get_poly (get_poly t z) y) x)
      (unit_poly (m.pair z (m.pair y x))))))
  have b := m.right m.identity
  have c := m.right b
  have d := m.right c
  exact m.pair three (m.pair (two (m.left b)) (m.pair (two (m.left c))
      (m.pair (one (m.left d)) (one (m.right d)))))

theorem get_fin {n : ℕ} (f : Fin n → W) (i : Fin n) :
    Slots.get (tab (Work.Index.fin n) f) (.nat i.val) = f i := by
  simpa only [addr,idx_fin] using get_tab (Work.Index.fin n) f i

theorem table_ok {l : ℕ} {g : FlowShop.Game.Projection.Net (Fin l)}
    (h : Build.Mask g) :
    Lists g (fun i => W.nat i.val) (table (gateTable (Work.Index.fin l) h)) := by
  have size : (gateTable (Work.Index.fin l) h).fst.list.length = l := by
    simp [gateTable,Work.Index.size,W.fst]
  have e := fin_covers l
  have yes (b : Bool) : (W.bit b).ok = b := rfl
  unfold table
  rw [size]
  constructor <;> intro t <;>
    simp only [nets,band,inv,copy,one,zero,gateTable,pref,suff,gather1,gather2,gather3,
      roll_ok e,guard_ok,unit_ok,get_fin,yes,decide_eq_true_eq]

/-- Simultaneously change the type of the wires and their numbering.
    The sparse tuples themselves do not change. -/
theorem renumber {A B : Type} (f : A ≃ B) (g : FlowShop.Game.Projection.Net A)
    (e : B → W) {r : W} (h : Lists g (fun i => e (f i)) r) :
    Lists (Raw.rename f g) e r := by
  constructor <;> intro t
  · rw [h.band]
    constructor
    · rintro ⟨x,y,z,a,b⟩
      exact ⟨f x,f y,f z,by simpa only [Raw.rename,Equiv.symm_apply_apply] using a,b⟩
    · rintro ⟨x,y,z,a,b⟩
      exact ⟨f.symm x,f.symm y,f.symm z,a,by simpa only [Equiv.apply_symm_apply] using b⟩
  · rw [h.inv]
    constructor
    · rintro ⟨x,y,a,b⟩
      exact ⟨f x,f y,by simpa only [Raw.rename,Equiv.symm_apply_apply] using a,b⟩
    · rintro ⟨x,y,a,b⟩
      exact ⟨f.symm x,f.symm y,a,by simpa only [Equiv.apply_symm_apply] using b⟩
  · rw [h.copy]
    constructor
    · rintro ⟨x,y,a,b⟩
      exact ⟨f x,f y,by simpa only [Raw.rename,Equiv.symm_apply_apply] using a,b⟩
    · rintro ⟨x,y,a,b⟩
      exact ⟨f.symm x,f.symm y,a,by simpa only [Equiv.apply_symm_apply] using b⟩
  · rw [h.one]
    constructor
    · rintro ⟨x,a,b⟩
      exact ⟨f x,by simpa only [Raw.rename,Equiv.symm_apply_apply] using a,b⟩
    · rintro ⟨x,a,b⟩
      exact ⟨f.symm x,a,by simpa only [Equiv.apply_symm_apply] using b⟩
  · rw [h.zero]
    constructor
    · rintro ⟨x,a,b⟩
      exact ⟨f x,by simpa only [Raw.rename,Equiv.symm_apply_apply] using a,b⟩
    · rintro ⟨x,a,b⟩
      exact ⟨f.symm x,a,by simpa only [Equiv.apply_symm_apply] using b⟩

end RecodeStep
end SharpFlow.Advice.Eliminate.GamePoly

