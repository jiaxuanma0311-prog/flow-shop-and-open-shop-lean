import JointAdjRead
import JointAdjRank
import JointAdjTariff

namespace SharpFlow.Advice.Eliminate.Wiring.Ordered
open CheckWork

/-- A circuit description at index n is used on words of length n+1.
The empty request is rejected without inspecting any circuit. -/
def source (C : ℕ → Access) (n : ℕ) := (C n).read

def tableFor (C : ℕ → Access) : ℕ → Table × ℕ
  | 0 => (⟨[],.lit false⟩,1)
  | n+1 => DAG.arrange (source C) n

def Acyclic (A : Access) :=
  Irreflexive (Relation.TransGen (fun i j : Fin A.size.1 => (A.edge i.val j.val).1 = true))

theorem with_rank {A : Access} (legal : A.Legal) (dag : Acyclic A) :
    A.Valid :=
  ⟨legal,height_of_acyclic A.size.1 (fun i j => (A.edge i j).1) dag⟩

theorem writtenFor (C : ℕ → Access) (n : ℕ) :
    (tableFor C n).1.rows.length ≤ (tableFor C n).2 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact DAG.written (source C) n

theorem boundFor {C : ℕ → Access} {t : ℕ → ℕ}
    (size : Small (fun n => (C n).size.1)) (ticks : Small t)
    (time : ∀ n, (C n).Timed (t n)) :
    Small (fun n => (tableFor C n).2) := by
  have r : Small (fun n => (source C n).2) :=
    (((Small.const 64).mul ((size.add (Small.const 1)).pow 2)).mul
      (ticks.add (Small.const 1))).mono (fun n => (C n).cost (time n))
  obtain ⟨e,le⟩ := DAG.fast (source C) (r.mono fun n => (C n).paid) r
  refine ⟨e,fun n => ?_⟩
  cases n with
  | zero => exact Nat.pow_pos (by decide)
  | succ n => exact (le n).trans (Nat.pow_le_pow_left (by omega) e)

end SharpFlow.Advice.Eliminate.Wiring.Ordered
