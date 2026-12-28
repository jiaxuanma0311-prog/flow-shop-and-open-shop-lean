import JointAdjLayers
namespace SharpFlow.Advice.Eliminate.Wiring.Ordered.DAG
open CheckWork
set_option maxHeartbeats 650000

/-- Charge even for rescanning the gate records each time a row is
needed. Copy the preceding prefix once for the list append. -/
def tariff (m read : ℕ) : ℕ → ℕ
  | 0 => read+1
  | r+1 => tariff m read r + (r*m + m*(read + 12) + 1)

theorem fee_eq (m read r : ℕ) :
    2 * tariff m read r =
      2*(read+1) + r*(m*(2*read+23+r)+2) := by
  induction r with
  | zero => simp [tariff]
  | succ r ih => rw [tariff,Nat.mul_add,ih]; ring

def arrange (source : ℕ → DAG × ℕ) (n : ℕ) : Table × ℕ :=
  let (G,t) := source n
  (G.table,tariff G.m t G.m)

variable (source : ℕ → DAG × ℕ)

theorem written (n : ℕ) : (arrange source n).1.rows.length ≤ (arrange source n).2 := by
  simp only [arrange,table_size]
  let m := (source n).1.m
  let r := (source n).2
  have h := fee_eq m r m
  have e : 2*m*m ≤ m*(m*(2*r+23+m)+2) := calc
    _ = m*(m*2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left m ((Nat.mul_le_mul_left m
       (show 2 ≤ 2*r+23+m by omega)).trans (Nat.le_add_right _ 2))
  rw [Nat.mul_assoc] at e
  change m*m ≤ tariff m r m
  omega

theorem fast (m : Small (fun n => (source n).1.m)) (t : Small (fun n => (source n).2)) :
    Small (fun n => (arrange source n).2) := by
  have a := (Small.const 2).mul (t.add (Small.const 1))
  have b := (((Small.const 2).mul t).add (Small.const 23)).add m
  apply (a.add (m.mul ((m.mul b).add (Small.const 2)))).mono
  intro n
  simp only [arrange]
  rw [←fee_eq]
  omega

end SharpFlow.Advice.Eliminate.Wiring.Ordered.DAG
