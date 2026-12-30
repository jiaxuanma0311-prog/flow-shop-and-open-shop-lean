import SharpComplete
/-! Section 3.3. Use the round layout in tick units, then assign actual
start times by the machine and job indices. No per-machine ranks are used. -/

namespace FinalT2.RoundGrid
open SharpFlow FlowShop.Compose
set_option maxHeartbeats 900000

/-- Indices are zero based. The initial b positions of a group are for
unit visits. A main operation occupies q nominal ticks and is run once. -/
def stamp (u b s q i j : ℕ) : ℕ := s*(u+b+1) + if q=0 then i+j else b

theorem pair {u b s q i j t c k l : ℕ} (small : i+j < b)
    (ord : s+q ≤ t) (strict : s < t ∨ i+j < k+l ∨ 0 < c) :
    stamp u b s q i j + (u*q+1) ≤ stamp u b t c k l := by
  unfold stamp
  by_cases h : q=0
  · subst q
    rw [if_pos rfl,Nat.mul_zero]
    by_cases st : s<t
    · have w := Nat.mul_le_mul_right (u+b+1) st
      rw [Nat.succ_mul] at w
      omega
    · have eq : s=t := by omega
      subst t
      split <;> omega
  · have hq : 1 ≤ q := by omega
    have a := Nat.mul_le_mul_left (b+1) hq
    have w := Nat.mul_le_mul_right (u+b+1) ord
    rw [if_neg h]
    apply le_trans _ (Nat.le_add_right _ _)
    rw [Nat.mul_one] at a
    rw [Nat.add_mul,show q*(u+b+1)=u*q+(b+1)*q by ring] at w
    omega

variable {m n R V P : ℕ}
def time (a : Plan m n R V) (u i j : ℕ) :=
   stamp u (m+n-1) (a.start i j) (a.extra i j) i j

theorem timed (a : Plan m n R V) (u : ℕ) :
    Schedule (fun i j => u*a.extra i j + 1) (time a u) m n
      (R*V*(u+(m+n-1)+1)+(m+n-1)) := by
  have h := a.relaxed
  constructor
  · intro i j hi hj
    have hh := pair (u:=u) (b:=m+n-1) (i:=i) (j:=j) (k:=0) (l:=0) (c:=1)
      (by omega) (h.cap i j hi hj) (by omega)
    simpa [time,stamp] using hh
  · intro i k j hik hk hj
    exact pair (by omega) (h.job i k j hik hk hj) (by omega)
  · intro i j l hi hj hl _ _
    rcases h.mach i j l hi (by omega) hl (by omega) with le|ge
    · exact Or.inl (pair (by omega) le (by omega))
    · by_cases q : a.start i l < a.start i j ∨ 0 < a.extra i j
      · exact Or.inr (pair (by omega) ge (by omega))
      · left
        apply pair (by omega) <;> omega

variable {a : Routes m n P}
/-- The same layout as in the reduction, in units of 4^(P-a) ticks. -/
def ticks (d : a.Layout) : Plan m n ((2*P-1)^2) (4^P) where
  owner := a.owner
  line := d.line
  rnd := d.roundId
  index := d.index
  q := fun i => 4^(a.exponent i)
  rounds := d.plan.rounds
  fits := by
    intro i hi
    have b := (d.valid i hi).2.2.2.2
    have y := Nat.mul_le_mul_right (4^a.exponent i) b
    rw [←pow_add, Nat.sub_add_cancel (a.valid i hi).2.le] at y
    exact y
  agree := by
    intro i k ik hk e g
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (n*m)) (d.plan.agree i k ik hk e g)
  ordered := d.plan.ordered
  sorted := d.sorted

def duration (m n P : ℕ) : ℕ :=
  (2*P-1)^2*4^P*((n*m+1)+(m+n-1)+1)+(m+n-1)

theorem grid (d : a.Layout) : Schedule a.matrix (time (ticks d) (n*m+1)) m n
    (duration m n P) := by
  have eq : a.matrix = fun i j => (n*m+1)*(ticks d).extra i j + 1 := by
    funext i j
    simp only [Routes.matrix, Plan.extra,ticks,work]
    split <;> simp
  rw [eq]
  exact timed _ _

theorem feasible (d : a.Layout) (hn : 16 ≤ n) :
    ∃ y, Schedule a.matrix y m n (duration m n P) ∧
      duration m n P ≤ 5*P^2*volume m n P := by
  refine ⟨_, grid d, ?_⟩
  unfold duration
  have H : 5*(m+n) ≤ n*m+1 := by
    have r := Nat.mul_le_mul_right m hn
    have t := a.n_le
    omega
  have hp := a.hp
  have hi' : 1 ≤ P^2*4^P := Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos (by decide))
  have aux := Nat.mul_le_mul_right (m+n) hi'
  rw [Nat.one_mul] at aux
  have p := Nat.pow_le_pow_left (Nat.sub_le (2*P) 1) 2
  have b : n*m+1+(m+n-1)+1 ≤ n*m+1+(m+n) := by omega
  calc
    _ ≤ (2*P)^2*4^P*((n*m+1)+(m+n))+P^2*4^P*(m+n) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ p) b)
        ((Nat.sub_le _ _).trans aux)
    _ = 4*P^2*volume m n P + P^2*4^P*(5*(m+n)) := by unfold volume; ring
    _ ≤ 4*P^2*volume m n P + P^2*4^P*(n*m+1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ H) _
    _ = _ := by unfold volume; ring

#print axioms timed
#print axioms grid
#print axioms feasible
end FinalT2.RoundGrid
