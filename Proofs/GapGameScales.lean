import GapGameReduce

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable {u z P b w N : ℕ}

/-- The first scale above the formula length overshoots by at most the
    eighth power, including the case of zero rounds. -/
theorem largest_scale (hu : 2 ≤ u) (length : u ≤ N) :
    ∃ k : ℕ, N ≤ u^(8^k) ∧ u^(8^k) ≤ N^8 := by
  have h (n : ℕ) : n < u^(8^n) := calc
    n < 2^n := Nat.lt_two_pow_self
    _ ≤ u^n := Nat.pow_le_pow_left hu n
    _ ≤ u^(8^n) := Nat.pow_le_pow_right (by omega)
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 8) n))
  have ex : ∃ k : ℕ, N ≤ u^(8^k) := ⟨N,(h N).le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases he : Nat.find ex with
  | zero => simpa using length.trans (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) N)
  | succ k =>
    have hm := Nat.find_min ex (m:=k) (by omega)
    rw [pow_succ, pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_ge hm) 8

/-- The least integer z-th upper root, its cutoff, and the promised
    sixteenth-power bound on the degree. -/
theorem choose_scale (hb : 10 ≤ b) (hz : 1024*b ≤ z) (large : 8^z ≤ P) :
    ∃ w : ℕ, P ≤ w^z ∧ (∀ t < w, t^z < P) ∧
      16 ≤ 2*w ∧ ((2*w)^(32*b))^16 ≤ P := by
  have zp : 0 < z := by omega
  have ex : ∃ w : ℕ, P ≤ w^z := ⟨P,Nat.le_self_pow zp.ne' _⟩
  let w := Nat.find ex
  have lo : P ≤ w^z := Nat.find_spec ex
  have minw (t : ℕ) (h : t < w) : t^z < P := lt_of_not_ge (Nat.find_min ex h)
  have eight := (Nat.pow_le_pow_iff_left zp.ne').mp (large.trans lo)
  refine ⟨w,lo,minw,by omega,?_⟩
  have cutoff : (2*w)^z ≤ P^2 := calc
    (2*w)^z ≤ (4*(w-1))^z := Nat.pow_le_pow_left (by omega) _
    _ = 4^z * (w-1)^z := mul_pow _ _ _
    _ ≤ P^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide : 4 ≤ 8) _).trans large)
        (minw (w-1) (by omega)).le
  let k := 32*b*16
  rw [←pow_mul]
  apply (Nat.pow_le_pow_iff_left zp.ne').mp
  rw [pow_right_comm]
  calc
    ((2*w)^z)^k ≤ (P^2)^k := Nat.pow_le_pow_left cutoff _
    _ ≤ P^z := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) large) (by unfold k; omega)

variable {V : Type} [Fintype E] [Fintype V] {φ : (V → Bool) → Bool}
    {G} {h top : ℕ}

theorem Bounded.repeated_edges (c : Bounded φ G top u b h) (z : ℕ)
    (maxScale : top ≤ N^8) (vars : Fintype.card V ≤ N) :
    Fintype.card (Fin (4*z) → E) ≤ N^((1+8*h)*(4*z)) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul N]
  exact Nat.pow_le_pow_left (c.le_polynomial maxScale vars) _

/-- The arbitrary linear order used to store the free entries of H can
    be supplied on any of the finite transcript tapes constructed above. -/
def tapeOrder (U : Type) [Fintype U] : LinearOrder U :=
  LinearOrder.lift' (Fintype.equivFin U) (Fintype.equivFin U).injective

#print axioms choose_scale
#print axioms largest_scale
#print axioms Bounded.repeated_edges

end
end FlowShop.Game.Projection
