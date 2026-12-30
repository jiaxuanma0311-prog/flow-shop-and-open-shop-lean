import T1.Scatter
import T1.CostLedger
import T1.CostPrepare
namespace FinalT1
open Finset
noncomputable section

def dispatch (li : Li) (r : Finset Row) (c : Finset Col) (A : Row → Col → ℝ) : Call :=
  if r.Nonempty then li.run r c (fun i j => A i.val j.val)
  else ⟨fun _ => false, 0, 0⟩

namespace Shop
variable (s : Shop) (v : Bool) (li : Li)

def issue (j : ℕ) (y : s.Op → ℤ) :=
  dispatch li (s.rowNames v j y) (s.colNames v j)
    (s.scatter v j y (s.events v j).toList)

theorem issue_eq (j : ℕ) (y : s.Op → ℤ) (hy : s.bounded y) :
    s.issue v li j y = call li (s.layout v j y) := by
  obtain ⟨r,c⟩ := s.names v j y hy
  have a : s.scatter v j y (s.events v j).toList = FinalT1.entry (s.layout v j y) :=
    funext fun i => funext fun b => s.scatter_ok v j y hy i b
  rw [issue,r,c,a]; rfl

theorem pos_bound (j : ℕ) (hj : j ≤ s.q) : s.bounded (s.x v li j) := by
  intro i
  have h := s.x_max v li j hj i
  exact ⟨s.x_nonneg v li j hj i,by omega⟩

/-- One physical pass over all operation-depth pairs, omitting inactive
tokens in the two nested loops and in the bisections and writes.
Read, arithmetic, comparison and write allowances include loop control. -/
def roundWork (j : ℕ) (y : s.Op → ℤ) :=
  let l := s.N+1
  let L := (s.events v j).card
  let r := (s.rowNames v j y).card
  let c := (s.colNames v j).card
  Cost.pass 8 6 5 6 (l*s.q) +
  Cost.pass 4 4 3 3 (L*(s.q+8)) +
  Cost.pass 12 4 8 6 (L^2+l^2) +
  Cost.pass 4 4 4 4 (L+l) +
  Cost.pass 1 2 1 1 (r*c) +
  Cost.pass 8 8 4 6 L +
  Cost.pass 8 8 6 4 (l*(s.q+8))

def rowCount (j : ℕ) := (rows (s.table v li j)).card
def colCount (j : ℕ) := (cols (s.table v li j)).card
def localWork (j : ℕ) := s.roundWork v j (s.x v li (j+1))

theorem roundWork_le (j : ℕ) (hj : j < s.q) :
    s.localWork v li j ≤ Cost.iteration (s.N+1) s.q (s.rowCount v li j) (s.colCount v li j) := by
  obtain ⟨r,c⟩ := s.names v j _ (s.pos_bound v li (j+1) hj)
  have a := (s.events_card v j hj).trans (Nat.mul_le_mul_right s.q (Nat.le_succ s.N))
  simp only [localWork,roundWork,r,c,rowCount,colCount,table,Cost.iteration,Cost.pass]
  gcongr

structure History where
  frozen : s.Op → ℕ
  localOps : ℕ
  liOps : ℕ
  liBits : ℕ

/-- Execute j levels in descending order and freeze the current class
immediately after its move. Lower levels cannot rewrite this class. -/
def loop : ℕ → (s.Op → ℤ) → s.History
  | 0,_ => ⟨fun _ => 0,0,0,0⟩
  | j+1,y =>
    let out := s.issue v li j y
    let y' := shift y (fun i => out.sign (s.job i.val,Cost.labels s v j i)) (2^j)
    let hold := fun i => (Cost.quotient s (y' i).toNat (2^j)).1 * 2^j
    let tail := loop j y'
    ⟨fun i => if Cost.stored s v i = j then hold i else tail.frozen i,
      s.roundWork v j y + tail.localOps, out.ops + tail.liOps, out.bits + tail.liBits⟩

def process := s.loop v li ((Cost.largest s).exponentFound+1) (fun i => Cost.basePos s v i)

theorem loop_spec (j : ℕ) (hj : j ≤ s.q) :
    let h := s.loop v li j (s.x v li j)
    (∀ i, s.e v i < j → h.frozen i = s.z v li i) ∧
    h.localOps = ∑ d ∈ range j, s.localWork v li d ∧
    h.liOps = ∑ d ∈ range j, (s.answer v li d).ops ∧
    h.liBits = ∑ d ∈ range j, (s.answer v li d).bits := by
  induction j with
  | zero => simp [loop]
  | succ j ih =>
    obtain ⟨f,a,b,c⟩ := ih (by omega)
    have issued : s.issue v li j (s.x v li (j+1)) = s.answer v li j :=
      s.issue_eq v li j _ (s.pos_bound v li _ hj)
    have eq : shift (s.x v li (j+1))
        (fun i => (s.answer v li j).sign (s.job i.val,Cost.labels s v j i)) (2^j) = s.x v li j := by
      simp only [(Cost.prefixExecution s v).1 j hj]
      exact (s.step_eq v li j hj).symm
    simp only [loop,issued,eq,Cost.stored_eq,sum_range_succ]
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      split
      next he =>
        rw [Cost.quotient_ok s _ (s.x_max v li j (by omega) i) _ (by positivity),z,he]
        rfl
      next => exact f i (by omega)
    · rw [a,add_comm]; rfl
    · rw [b,add_comm]
    · rw [c,add_comm]

theorem process_spec :
    let h := s.process v li
    h.frozen = s.z v li ∧
    h.localOps = ∑ j : Fin s.q, s.localWork v li j.val ∧
    h.liOps = ∑ j : Fin s.q, (s.answer v li j.val).ops ∧
    h.liBits = ∑ j : Fin s.q, (s.answer v li j.val).bits := by
  have hx : (fun i => (Cost.basePos s v i:ℤ)) = s.x v li s.q := by
    funext i; rw [Cost.basePos_spec,s.start_pos]
  simp only [process,(Cost.lengthExecution s v).1,hx,Fin.sum_univ_eq_sum_range]
  obtain ⟨f,a,b,c⟩ := s.loop_spec v li s.q le_rfl
  rw [Fin.sum_univ_eq_sum_range (fun d => (s.answer v li d).ops) s.q,
      Fin.sum_univ_eq_sum_range (fun d => (s.answer v li d).bits) s.q]
  exact ⟨funext (fun i => f i (s.lt_q v i)),a,b,c⟩

end Shop
end
end FinalT1
