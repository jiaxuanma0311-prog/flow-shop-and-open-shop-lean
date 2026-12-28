import CheckWorkProgram

namespace SharpFlow.Advice.Eliminate.CheckWork

theorem total_le (n : Nat) (f : Nat → Nat) (b : Nat)
    (p : ∀ j, j < n → f j ≤ b) : total n f ≤ n*b := by
  have aux (l : List Nat) (h : ∀ x ∈ l, x ≤ b) : l.sum ≤ l.length*b := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
      exact Nat.add_le_add (h a (by simp)) (ih fun z hz => h z (by simp [hz]))
  let l := List.ofFn fun j : Fin n => f j
  have h : ∀ x ∈ l, x ≤ b := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact p j j.isLt
  have t := aux l h
  rw [show l.length = n from List.length_ofFn] at t
  exact t

theorem loop_le (n : Nat) (f : Nat → Nat) (b : Nat) (base : 4 ≤ b)
    (p : ∀ j, j < n → f j ≤ b) : 4 + total n f ≤ (n+1)*b := by
  rw [Nat.succ_mul]
  have := total_le n f b p
  omega

namespace Code

/-- Operational count for evaluation on the given input. Scans charge
even the terminating cell. Each iteration pays separately for binding,
arithmetic, list storage, advancing indices and testing for termination.
The conditional visits just the branch actually taken. -/
def steps (i : Nat) (x w : Bits) : Code → List Nat → Nat
  | .num d, _ => d.work i + 2
  | .idx j, s => min j s.length + 2
  | .bit t a, s => steps i x w a s + (if t then w else x).length + 3
  | .op _ a b, s => steps i x w a s + steps i x w b s + 2
  | .zero a b c, s =>
    steps i x w a s + (if eval i x w a s = 0 then steps i x w b s else steps i x w c s) + 3
  | .power a b, _ => a.work i + b.work i + 4*(b.val i+1) + 2
  | .sum d a, s => d.work i + (4 + total (d.val i) (fun j => steps i x w a (j::s) + 8))
  | .mat n m a c z, s =>
    n.work i + m.work i +
    (4 + total (m.val i) (fun q => steps i x w a (q::s) + 8)) +
    (4 + total (n.val i) (fun k => 4 + total (m.val i) fun q => 4 + total (m.val i) fun j =>
      steps i x w c (j::q::k::s) + (j+1) + 20)) +
    (4 + total (m.val i) (fun j => steps i x w z (j::s) + (j+1) + 12))

theorem steps_le (e : Code) (i : Nat) (x w : Bits) (s : List Nat) (u : Nat)
    (hu : x.length + w.length + s.length ≤ u) :
    steps i x w e s ≤ work i u e := by
  induction e generalizing s u with
  | num _ => exact Nat.le_refl _
  | idx j => rw [steps,work]; omega
  | bit t a ih =>
    rw [steps,work]
    have := ih s u hu
    split <;> omega
  | op _ _ _ a b =>
    rw [steps,work]
    exact Nat.add_le_add_right (Nat.add_le_add (a s u hu) (b s u hu)) _
  | zero _ _ _ a b c =>
    rw [steps,work]
    have := a s u hu
    have hb := b s u hu
    have hc := c s u hu
    split <;> omega
  | power _ _ => exact Nat.le_refl _
  | sum d a ih =>
    rw [steps,work]
    apply Nat.add_le_add_left
    apply loop_le _ _ _ (by omega)
    intro j _
    exact Nat.add_le_add_right (ih (j::s) (u+1) (by simp; omega)) _
  | mat n m a c z ia ic iz =>
    rw [steps,work]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ?_ _) ?_) ?_
    · apply loop_le _ _ _ (by omega)
      intro q _
      exact Nat.add_le_add_right (ia (q::s) (u+1) (by simp; omega)) _
    · have aux {r : Nat} (hr : 4 ≤ r) : 4 ≤ (m.val i+1)*r :=
        Nat.le_trans hr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      apply loop_le _ _ _ (aux (aux (by omega)))
      intro k _
      apply loop_le _ _ _ (aux (by omega))
      intro q _
      apply loop_le _ _ _ (by omega)
      intro j hj
      have := ic (j::q::k::s) (u+3) (by simp; omega)
      omega
    · apply loop_le _ _ _ (by omega)
      intro j hj
      have := iz (j::s) (u+1) (by simp; omega)
      omega

end Code

def time (e : Code) (i : Nat) (x w : Bits) :=
  (x.length + w.length + i + 2 + e.steps i x w []) *
    (16 * (size e i (x.length+w.length))^2)

theorem time_le (e : Code) (i : Nat) (x w : Bits) :
    time e i x w ≤ bill e i (x.length+w.length) := by
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (e.steps_le i x w []
    (x.length + w.length) (by simp)) _)

end SharpFlow.Advice.Eliminate.CheckWork
