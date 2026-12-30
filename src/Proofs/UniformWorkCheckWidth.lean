import UniformWorkCheckDim

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open CheckWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D : Class} {m : Native D}


namespace Checker

def numbers (s : W) := s.list.map W.num

theorem nth_num (s : W) (j : Nat) :
    (numbers s)[j]?.getD 0 = (s.list[j]?.getD (.nat 0)).num := by
  rw [numbers,List.getElem?_map]
  cases s.list[j]? <;> rfl

theorem num_array (xs : List Nat) : numbers (seq (xs.map W.nat)) = xs := by
  simp [numbers,List.map_map,Function.comp_def,W.num]

theorem scope (s : W) {v : Nat} (h : s.mass < v) : Scope (numbers s) v := by
  intro j
  rw [nth_num]
  cases e : s.list[j]? with
  | none => exact Fits.zero _
  | some y =>
    obtain ⟨p,rfl⟩ := List.getElem?_eq_some_iff.mp e
    have b := (s.list[j]).numeric.trans (s.member _ (List.getElem_mem p))
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=s.list[j].num)))
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt b h)))

theorem list_of_range (f : Nat → Nat) (n : Nat) :
    (List.range n).map f = List.ofFn (fun j : Fin n => f j.val) := by
  apply List.ext_getElem
  · simp
  intro j h1 h2
  simp

theorem table (h : CheckOps m) {u : W → W} (hu : m.poly u) (d : Dim)
    (f : W → Nat → Nat)
    (hf : m.poly (fun t => W.nat (f t.fst t.snd.num))) :
    m.poly (fun s => seq ((List.ofFn
      (fun j : Fin (d.val (u s).list.length) => f s j.val)).map W.nat)) := by
  have t := m.map (check_indices h hu d) hf
  simp only [list_seq,List.map_map,Function.comp_def,W.num,W.fst,W.snd] at t
  simp only [←list_of_range,List.map_map,Function.comp_def]
  exact t

theorem sum (h : CheckOps m) {u : W → W} (hu : m.poly u) (d : Dim)
    (f : W → Nat → Nat)
    (hf : m.poly (fun t => W.nat (f t.fst t.snd.num))) :
    m.poly (fun s => W.nat (total (d.val (u s).list.length) (f s))) := by
  have t := m.sum (table h hu d f hf)
  simp only [list_seq,List.map_map,Function.comp_def,W.num,show (fun n : Nat => n) = id from rfl,List.map_id] at t
  exact t

theorem val_mono (d : Dim) {i j : Nat} (ij : i ≤ j) : d.val i ≤ d.val j := by
  induction d with
  | lit _ => exact Nat.le_refl _
  | param => exact Nat.add_le_add_right ij _
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b
  | pred _ a => exact Nat.sub_le_sub_right a _
  | cover _ a => exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (log_up a))
  | power _ k a => exact Nat.pow_le_pow_left a k

theorem width_mono (e : Code) {i j v w : Nat} (ij : i ≤ j) (vw : v ≤ w) :
    e.width i v ≤ e.width j w := by
  induction e generalizing v w with
  | num d => exact Nat.succ_le_succ (val_mono d ij)
  | idx _ => exact Nat.succ_le_succ vw
  | bit _ _ ih => exact Nat.succ_le_succ (ih vw)
  | op _ _ _ a b => exact Nat.succ_le_succ (Nat.add_le_add (a vw) (b vw))
  | zero _ _ _ a b c => exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (a vw) (b vw)) (c vw))
  | power a b => exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ (val_mono a ij))
      (Nat.succ_le_succ (val_mono b ij)))
  | sum d _ a =>
    have u := val_mono d ij
    exact Nat.succ_le_succ (Nat.add_le_add (a (Nat.add_le_add vw u)) u)
  | mat n l _ _ _ a c z =>
    have nl := val_mono n ij
    have ll := val_mono l ij
    have a' := a (Nat.add_le_add vw ll)
    have z' := z (Nat.add_le_add vw ll)
    have c' := c (Nat.add_le_add (Nat.add_le_add vw nl) ll)
    have mid := Nat.mul_le_mul (Nat.succ_le_succ nl) (Nat.succ_le_succ (Nat.add_le_add c' ll))
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a' mid) z') ll)

end Checker

end SharpFlow.Advice.Eliminate.UniformWork
