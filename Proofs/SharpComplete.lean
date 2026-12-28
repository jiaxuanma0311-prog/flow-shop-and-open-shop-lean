import SharpMatrix
namespace SharpFlow
open FlowShop.Compose
namespace Routes
variable {m n P : ℕ}

/-- A subline ID encodes layer, vertex, inner position and shift.
    Outer offsets depend on the job, inner offsets on job and layer.
    The level rule records the equality on the chosen subline. -/
structure Layout (a : Routes m n P) where
  line : ℕ → ℕ
  layer : ℕ → ℕ
  inner : ℕ → ℕ
  index : ℕ → ℕ
  outerOffset : ℕ → ℕ
  innerOffset : ℕ → ℕ → ℕ
  valid : ∀ i, i < m → layer i < P ∧ inner i < P ∧
    outerOffset (a.owner i) < P ∧ innerOffset (a.owner i) (layer i) < P ∧
    index i < 4^(P-a.exponent i)
  sorted : ∀ i k, i ≤ k → k < m → line i ≤ line k
  same : ∀ i k, i < k → k < m → line i = line k →
    layer i = layer k ∧ inner i = inner k
  route : ∀ i k, i < k → k < m → a.owner i = a.owner k →
    layer i < layer k ∨ layer i = layer k ∧
    (inner i < inner k ∨ inner i = inner k ∧ line i = line k ∧ index i < index k)
  level : ℕ → ℕ → ℕ → ℕ
  consistent : ∀ i, i < m → a.exponent i = level (line i)
    (outerOffset (a.owner i)) (innerOffset (a.owner i) (layer i))

namespace Layout
variable {a : Routes m n P} (d : Layout a)
def outer (i : ℕ) := d.layer i+d.outerOffset (a.owner i)
def within (i : ℕ) := d.inner i+d.innerOffset (a.owner i) (d.layer i)
def roundId (i : ℕ) := d.outer i*(2*P-1)+d.within i

theorem dims {i : ℕ} (hi : i < m) : d.outer i < 2*P-1 ∧ d.within i < 2*P-1 := by
  have := d.valid i hi
  unfold outer within
  omega

theorem before {i k : ℕ} (hi : i < m) (h : d.outer i < d.outer k) :
    d.roundId i < d.roundId k := by
  have z := Nat.mul_le_mul_right (2*P-1) h
  rw [Nat.succ_mul] at z
  have w := (d.dims hi).2
  unfold roundId
  omega

def plan : Plan m n ((2*P-1)^2) (volume m n P) where
  owner := a.owner
  line := d.line
  rnd := d.roundId
  index := d.index
  q := fun i => (n*m+1)*4^(a.exponent i)
  rounds := by
    intro i hi
    obtain ⟨u,v⟩ := d.dims hi
    have h := Nat.mul_le_mul_right (2*P-1) u
    rw [Nat.succ_mul] at h
    unfold roundId
    rw [pow_two]
    omega
  fits := by
    intro i hi
    have he := (a.valid i hi).2
    have h := (d.valid i hi).2.2.2.2
    calc
      _ ≤ 4^(P-a.exponent i)*((n*m+1)*4^a.exponent i) :=
        Nat.mul_le_mul_right _ h
      _ = (n*m+1)*(4^(P-a.exponent i)*4^a.exponent i) := by ring
      _ = volume m n P := by rw [← pow_add,Nat.sub_add_cancel he.le]; rfl
  agree := by
    intro i k ik hk line eq
    have hi := ik.trans hk
    obtain ⟨l,w⟩ := d.same i k ik hk line
    have b : d.outer i = d.outer k := by
      rcases lt_trichotomy (d.outer i) (d.outer k) with h|h|h
      · exact False.elim ((d.before hi h).ne eq)
      · exact h
      · exact False.elim ((d.before hk h).ne eq.symm)
    have c : d.within i = d.within k := by
      unfold roundId at eq
      rw [b] at eq
      exact Nat.add_left_cancel eq
    unfold outer at b
    unfold within at c
    rw [l] at b
    rw [w] at c
    rw [d.consistent i hi,d.consistent k hk,line,Nat.add_left_cancel b,Nat.add_left_cancel c]
  ordered := by
    intro i k ik hk e
    rcases d.route i k ik hk e with lt|⟨l,lt|⟨w,x,y⟩⟩
    · exact Or.inl (d.before (ik.trans hk) (by unfold outer; rw [e]; omega))
    · left
      unfold roundId outer within
      rw [l,e]
      omega
    · exact Or.inr ⟨by simp only [roundId,outer,within,l,w,e],x,y⟩
  sorted := d.sorted

theorem complete (d : Layout a) : ∃ s, Schedule a.matrix s m n ((2*P-1)^2*volume m n P+m*n) ∧
    (2*P-1)^2*volume m n P+m*n ≤ 5*P^2*volume m n P := by
  have eq : a.matrix = fun i j => d.plan.extra i j + 1 := by
    funext i j
    simp only [matrix,Plan.extra,plan,work]
    split <;> rfl
  refine ⟨_,eq.symm ▸ d.plan.schedule,?_⟩
  have va : m*n ≤ volume m n P := by
    rw [Nat.mul_comm m n]
    exact (Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 4)))
  have le := Nat.pow_le_pow_left (Nat.sub_le (2*P) 1) 2
  have hp : 1 ≤ P^2 := Nat.pow_pos a.hp
  calc
    _ ≤ (2*P)^2*volume m n P+P^2*volume m n P :=
      Nat.add_le_add (Nat.mul_le_mul_right _ le) (va.trans (Nat.le_mul_of_pos_left _ hp))
    _ = _ := by ring

end Layout
end Routes
end SharpFlow
