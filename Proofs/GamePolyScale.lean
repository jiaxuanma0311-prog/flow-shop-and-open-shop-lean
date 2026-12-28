import GamePolyState
import UniformWorkCheckDim
import GapGameWorkBuildScales
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork CheckWork
namespace Scale

variable {D : Class} {m : Native D}

theorem fixed_pow {f : W → W} (hf : m.poly f) (z : ℕ) :
    m.poly (fun s => W.nat ((f s).num^z)) := by
  induction z with
  | zero => simp only [pow_zero]; exact m.const (.nat 1)
  | succ z ih =>
    have t := m.mul ih hf
    simp only [W.num,←pow_succ] at t
    exact t

theorem width_poly (h : CheckOps m) (z : ℕ) :
    m.poly (fun s => W.nat (Build.width s.list.length z)) := by
  let g := fun s : W => Build.search (fun j => decide (s.list.length ≤ j^z))
  have p := m.len (m.left (m.left m.identity))
  have r := m.right m.identity
  have t := m.branch (m.le p (fixed_pow r z)) r
    (m.add (m.right (m.left m.identity)) (m.const (.nat 1)))
  refine h.loop (n:=fun s => s.list.length) (F:=fun s i => .nat (g s i))
    (Small.par.add Small.par) m.identity (m.len m.identity) (m.const (.nat 0)) t ?_ ?_
  · intro s i _
    simp only [g,Build.search,W.fst,W.snd,W.num,W.ok,decide_eq_true_eq,apply_ite W.nat]
  · intro s i hi
    change i ≤ s.list.length at hi
    have t := (Build.search_spec (fun j => decide (s.list.length ≤ j^z)) i).1
    change g s i ≤ i at t
    have b := s.len_bound
    have e := Nat.log2_le_self (g s i)
    simp only [W.mass]
    omega

def walk (u N : ℕ) (i : ℕ) : ℕ :=
  Build.search (fun j => decide (N ≤ u^(8^j))) i

def level (u N i : ℕ) := u^(8^(walk u N i))

theorem walk_free (u N i : ℕ) (bad : ¬N ≤ level u N i) : walk u N i = i := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold level walk at bad
    unfold walk
    rw [Build.search] at bad ⊢
    split
    · rename_i t
      rw [if_pos t] at bad
      exact (bad (of_decide_eq_true t)).elim
    · rfl

theorem level_bound (u N i : ℕ) : level u N i ≤ u + N^8 := by
  induction i with
  | zero => simp [level,walk,Build.search]
  | succ i ih =>
    change u^(8^(if decide (N ≤ level u N i) then walk u N i else i+1)) ≤ u + N^8
    simp only [decide_eq_true_eq]
    split
    · exact ih
    · rename_i bad
      rw [←walk_free _ _ _ bad,pow_succ,pow_mul]
      exact (Nat.pow_le_pow_left (le_of_not_ge bad) _).trans (Nat.le_add_left _ _)

def pair (u N i : ℕ) := W.pair (.nat (walk u N i)) (.nat (level u N i))

theorem next (u N i : ℕ) :
    (if N ≤ level u N i then pair u N i
     else W.pair (.nat (i+1)) (.nat (level u N i ^ 8))) = pair u N (i+1) := by
  have a : walk u N (i+1) = if N ≤ level u N i then walk u N i else i+1 := by
    unfold walk level
    rw [Build.search]
    simp only [decide_eq_true_eq,walk]
  split
  · rename_i e
    rw [if_pos e] at a
    unfold pair level
    rw [a]
  · rename_i e
    rw [if_neg e] at a
    simp only [pair,level,a,walk_free _ _ _ e,pow_succ,pow_mul]

/-- Evaluate the current power only while the threshold has not been reached. -/
theorem depths (h : CheckOps m) :
    m.poly (fun s => pair s.fst.num s.snd.list.length s.snd.list.length) := by
  have r := m.right m.identity
  have init := m.pair (m.const (.nat 0)) (m.add (m.left m.identity) (m.const (.nat 0)))
  have start : m.poly (fun s => pair s.fst.num s.snd.list.length 0) := by
    simp only [pair,level,walk,Build.search,pow_zero,pow_one]
    exact init
  have a := m.right (m.left m.identity)
  have b := m.right (m.left (m.left m.identity))
  have step := m.branch (m.le (m.len b) (m.right r)) r
    (m.pair (m.add a (m.const (.nat 1))) (fixed_pow (m.right r) 8))
  refine h.loop (n:=fun s => s.snd.list.length)
    (F:=fun s i => pair s.fst.num s.snd.list.length i)
    (Small.par.add (Small.par.add (Small.par.add ((Small.par.pow 8).add (Small.const 8)))))
    (m.pair (m.left m.identity) r) (m.len r) start step ?_ ?_
  · intro s i _
    change (if (W.bit (decide (s.snd.list.length ≤ (pair s.fst.num s.snd.list.length i).snd.num))).ok then
      pair s.fst.num s.snd.list.length i else
      W.pair (.nat (i+1)) (.nat ((pair s.fst.num s.snd.list.length i).snd.num ^ 8))) = _
    simp only [W.ok,decide_eq_true_eq]
    exact next _ _ _
  · intro s i hi
    change i ≤ s.snd.list.length at hi
    have n := s.snd.len_bound
    have k : walk s.fst.num s.snd.list.length i ≤ i := (Build.search_spec _ _).1
    have p := Nat.log2_le_self (walk s.fst.num s.snd.list.length i)
    have q := (log_up (level_bound s.fst.num s.snd.list.length i)).trans (log_add _ _)
    have y := s.fst.numeric
    have z := (Nat.log2_le_self (s.snd.list.length^8)).trans
      (Nat.pow_le_pow_left (show s.snd.list.length ≤ s.fst.mass + s.snd.mass + 1 + 2 by omega) 8)
    simp only [pair,W.mass]
    omega

def decode (z : ℕ) (s : W) :=
  let u := 2 * Build.width s.fst.list.length z
  W.pair (.nat u) (pair u s.snd.list.length s.snd.list.length)

theorem decode_poly (h : CheckOps m) (z : ℕ) : m.poly (decode z) := by
  have u := m.mul (m.const (.nat 2)) (m.compose (m.left m.identity) (width_poly h z))
  exact m.pair u (m.compose (m.pair u (m.right m.identity)) (depths h))

theorem decode_ok (P N : W) (z : ℕ) :
    let u := 2 * Build.width P.list.length z
    let n := Build.depth u N.list.length
    decode z (.pair P N) = .pair (.nat u) (.pair (.nat n) (.nat (u^(8^n)))) :=
  rfl
end Scale

end SharpFlow.Advice.Eliminate.GamePoly
