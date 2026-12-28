import UniformWorkCheckBase
import UniformWorkHeader
import JointConcrete

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply
open FlowShop.Game.Projection.Bundle.Apply.Work.Build (width)
open CheckWork (Small)
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

namespace ScaleProgram

theorem fixed_power {x : W → W} (hx : m.poly x) (k : Nat) :
    m.poly (fun s => W.nat ((x s).num ^ k)) := by
  induction k with
  | zero => simp only [Nat.pow_zero]; exact m.const (.nat 1)
  | succ k ih =>
    have step := m.mul ih hx
    simp only [W.num,←Nat.pow_succ] at step
    exact step

/-- Scan for the least width. The exponent is fixed by the reduction,
and the register never exceeds the number of completed steps. -/
theorem compute_width (h : CheckOps m) {i : W → W} (hi : m.poly i) (z : Nat) :
    m.poly (fun s => W.nat (width ((i s).list.length+2) z)) := by
  let P := fun s => (i s).list.length+2
  let test := fun s j => decide (P s ≤ j^z)
  let F := fun s k => W.nat (Work.Build.search (test s) k)
  have n := m.add (m.len hi) (m.const (.nat 2))
  have a := m.right m.identity
  have past := m.left (m.left m.identity)
  have ok := m.le (m.compose past n) (fixed_power a z)
  have nxt := m.add (m.right (m.left m.identity)) (m.const (.nat 1))
  have step := m.branch ok a nxt
  refine h.loop (F:=F) (n:=P) ((Small.par.add Small.par).add (Small.const 2))
    hi n (m.const (.nat 0)) step ?_ ?_
  · intro s k _
    simp only [F,test,P,W.fst,W.snd,W.num,W.ok,Work.Build.search,apply_ite W.nat]
  · intro s k hk
    have j := (Work.Build.search_spec (test s) k).1
    have b := Nat.log2_le_self (Work.Build.search (test s) k)
    have e := (i s).len_bound
    simp only [F,W.mass]
    unfold P at hk ⊢
    omega

def candidate (u q k : Nat) := Work.Build.search (fun j => decide (q ≤ u^(8^j))) k
def value (u q k : Nat) := u^(8^(candidate u q k))

private theorem next_candidate (u q k : Nat) :
    candidate u q (k+1) = if q ≤ value u q k then candidate u q k else k+1 := by
  unfold value candidate
  simp only [Work.Build.search,decide_eq_true_eq]

private theorem active (u q k : Nat) (bad : ¬ q ≤ value u q k) :
    candidate u q k = k := by
  cases k with
  | zero => rfl
  | succ k =>
    by_cases e : q ≤ value u q k
    · have eq := (next_candidate u q k).trans (if_pos e)
      unfold value at bad
      rw [eq] at bad
      exact (bad e).elim
    exact (next_candidate u q k).trans (if_neg e)

/-- Carry the last power as part of the state. A failed test advances
the exponent by a factor of eight. A successful test freezes both
registers, including in all later clock cycles. -/
theorem next_value (u q k : Nat) :
    value u q (k+1) = if q ≤ value u q k then value u q k else (value u q k)^8 := by
  change u^(8^(candidate u q (k+1))) = _
  rw [next_candidate]
  by_cases e : q ≤ value u q k
  · rw [if_pos e,if_pos e]; rfl
  rw [if_neg e,if_neg e,Nat.pow_succ,Nat.pow_mul]
  unfold value
  rw [active u q k e]

theorem value_bound (u q k : Nat) : (value u q k).log2 ≤ u.log2 + q^8 := by
  induction k with
  | zero =>
    change (u^(8^0)).log2 ≤ _
    simp
  | succ k ih =>
    rw [next_value]
    split
    · exact ih
    rename_i e
    exact (Nat.log2_le_self _).trans ((Nat.pow_le_pow_left (le_of_not_ge e) 8).trans
      (Nat.le_add_left _ _))

def record (u q k : Nat) := W.pair (.nat (candidate u q k)) (.nat (value u q k))

theorem compute_depth (h : CheckOps m) {q : W → W} {u : W → Nat}
    (hq : m.poly q) (hu : m.poly (fun s => W.nat (u s))) :
    m.poly (fun s => record (u s) (q s).list.length (q s).list.length) := by
  have old := m.right m.identity
  have score := m.right old
  have past := m.left (m.left m.identity)
  have ok := m.le (m.len (m.compose past hq)) score
  have nxt := m.add (m.right (m.left m.identity)) (m.const (.nat 1))
  have step := m.branch ok old (m.pair nxt (fixed_power score 8))
  have init : m.poly (fun s => record (u s) (q s).list.length 0) := by
    simp only [record,value,candidate,Work.Build.search,Nat.pow_zero,Nat.pow_one]
    exact m.pair (m.const (.nat 0)) hu
  refine h.loop (F:=fun s => record (u s) (q s).list.length)
    (n:=fun s => (q s).list.length)
    ((((Small.par.add Small.par).add Small.par).add (Small.par.pow 8)).add (Small.const 5))
    (m.pair hu hq) (m.len hq) init step ?_ ?_
  · intro s k _
    simp only [record,W.fst,W.snd,W.num,W.ok,decide_eq_true_eq,next_candidate,next_value]
    split <;> rfl
  · intro s k hk
    change k ≤ (q s).list.length at hk
    have j : candidate (u s) (q s).list.length k ≤ k :=
      (Work.Build.search_spec _ k).1
    have low := Nat.log2_le_self (candidate (u s) (q s).list.length k)
    have val := value_bound (u s) (q s).list.length k
    have len := (q s).len_bound
    have pw := Nat.pow_le_pow_left
      (show (q s).list.length ≤ (u s).log2+2+(q s).mass+1+2 by omega) 8
    simp only [record,W.mass]
    omega

def scales (z q i : Nat) :=
  let w := width (i+2) z
  let n := Work.Build.depth (2*w) q
  W.pair (.nat w) (.pair (.nat n) (.nat ((2*w)^(8^n))))

/-- Bind the width once, then use the same numeral to start the
depth search and to form the first output field. -/
theorem compute (h : CheckOps m) (z : Nat) :
    m.poly (fun s => scales z s.fst.list.length s.snd.list.length) := by
  have q := m.left m.identity
  have i := m.right m.identity
  have args := m.pair q (compute_width h i z)
  have start := m.mul (m.const (.nat 2)) i
  have rest := compute_depth h q start
  exact m.compose args (m.pair i rest)

end ScaleProgram

theorem scale_program (h : CheckOps m) (z : Nat) :
    ∃ f, m.poly f ∧ ∀ (q i : W),
      let w := width (i.list.length+2) z
      let n := Work.Build.depth (2*w) q.list.length
      f (.pair q i) = .pair (.nat w) (.pair (.nat n) (.nat ((2*w)^(8^n)))) :=
  ⟨_,ScaleProgram.compute h z,fun _ _ => rfl⟩

/-- Match the actual parameters of the large branch. Only the definitional
choice t=i+1 and the output identities of the compiled result enter the
matching argument. The program has no access to this result. -/
theorem scale_realized (h : CheckOps m) (z : Nat) :
    ∃ f, m.poly f ∧
      ∀ {p : Parameters} {a L i : Nat}
        (H : SharpFlow.Tests.Ports.Numbered.Provider)
        {G : Work.Provider p} (Q : Work.Build.Tables G)
        (F : Formula) (x v : Bits) (k : Nat) (ds : Literature.DS14)
        (ok : p.Fits a) (hz : 1024*a ≤ z)
        (r : Wiring.Range p a z L (F.input x v k).length i)
        (q u : W), q.list.length = (F.input x v k).length → u.list.length = i →
        let y := Work.Build.realize H Q F x v k ds ok hz r.localSize r.lower r.upper (t:=i+1)
        f (.pair q u) = .pair (.nat y.w) (.pair (.nat y.bills.length) (.nat y.top)) := by
  obtain ⟨f,hf,e⟩ := scale_program h z
  refine ⟨f,hf,?_⟩
  intro p a L i H G Q F x v k ds ok hz r q u hq hu y
  have t := e q u
  dsimp only at t
  rw [y.top_eq,y.count,y.width_eq]
  rw [hq,hu] at t
  exact t

#print axioms scale_program
#print axioms scale_realized

end SharpFlow.Advice.Eliminate.UniformWork
