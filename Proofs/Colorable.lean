import Independent

/-! Section 3.4. Use a rank on the entire square to insert unit visits.
The tie rule places nominally empty visits before positive blocks at the
same time. It also handles the zero visits in the original matrix. -/
namespace FlowShop.Colorable
open FlowShop.Balance FlowShop.Independent

theorem strict_total {f g : Nat → Nat} {n a : Nat} (ha : a < n)
    (h : ∀ i, i < n → f i ≤ g i) (he : f a < g a) : total f n < total g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pre := fun i (hi : i < n) => h i (by omega)
    have last := h n (by omega)
    rw [total, total]
    by_cases eq : a = n
    · subst a
      have := tot_le pre
      omega
    · have := ih (by omega) pre
      omega

def before (a b : Matrix) (i j k l : Nat) : Prop :=
  a i j < a k l ∨ (a i j = a k l ∧
    (b i j < b k l ∨ (b i j = b k l ∧ (i < k ∨ (i = k ∧ j < l)))))

noncomputable def rank (a b : Matrix) (m i j : Nat) :=
  total (fun u => total (fun v => bit (before a b u v i j)) m) m

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · rw [yes hp, yes (h hp)]; exact Nat.le_refl _
  · rw [no hp]; exact Nat.zero_le _

theorem rank_lt {a b : Matrix} {m i j k l : Nat} (hi : i < m) (hj : j < m)
    (h : before a b i j k l) : rank a b m i j < rank a b m k l := by
  have le : ∀ u v, bit (before a b u v i j) ≤ bit (before a b u v k l) := by
    intro u v
    apply bit_mono
    unfold before at *
    omega
  unfold rank
  refine strict_total hi (fun u _ => tot_le fun v _ => le u v) ?_
  refine strict_total hj (fun v _ => le i v) ?_
  rw [yes h, no (show ¬before a b i j i j by unfold before; omega)]
  decide

theorem rank_max {a b : Matrix} {m i j : Nat} (hi : i < m) (hj : j < m) :
    rank a b m i j < m^2 := by
  have le : ∀ u v, bit (before a b u v i j) ≤ 1 := by
    intro u v
    unfold bit
    split <;> omega
  have eq : total (fun _ => total (fun _ => 1) m) m = m^2 := by
    simp only [tot_const, Nat.mul_one, Nat.pow_two]
  rw [← eq]
  unfold rank
  refine strict_total hi (fun u _ => tot_le fun v _ => le u v) ?_
  refine strict_total hj (fun v _ => le i v) ?_
  rw [no (show ¬before a b i j i j by unfold before; omega)]
  decide

theorem insert_units {p a b : Matrix} {m C : Nat}
    (cap : ∀ i j, i < m → j < m → a i j+b i j ≤ C)
    (cost : ∀ i j, i < m → j < m → p i j ≤ b i j+1)
    (chain : ∀ i k j, i < k → k < m → j < m → a i j+b i j ≤ a k j)
    (sep : ∀ i j l, i < m → j < l → l < m → 0 < p i j → 0 < p i l →
      a i j+b i j ≤ a i l ∨ a i l+b i l ≤ a i j) :
    Sched p m (C+m^2) := by
  refine ⟨fun i j => a i j + rank a b m i j, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro i j hi hj
    have := rank_max (a:=a) (b:=b) hi hj
    have := cap i j hi hj
    have := cost i j hi hj
    omega
  · intro i k j hik hk hj
    have h := chain i k j hik hk hj
    have := cost i j (by omega) hj
    have lt := rank_lt (show i < m by omega) hj
      (show before a b i j k j by unfold before; omega)
    omega
  · intro i j l hi hjl hl hp hq
    have hj : j < m := by omega
    have h := sep i j l hi hjl hl hp hq
    by_cases e : before a b i j i l
    · left
      have lt := rank_lt hi hj e
      have := cost i j hi hj
      unfold before at e
      omega
    · right
      have lt := rank_lt hi hl (show before a b i l i j by unfold before at *; omega)
      have := cost i l hi hl
      unfold before at e
      omega

/-- Data independent of the coloring. Each machine has one owner vertex.
A job is indexed within its segment by lane. 'place' counts the principal
operations strictly before a machine and 'flag' marks the principal ones. -/
structure Blocks (p : Matrix) (edge : Nat → Nat → Prop) (m V Q : Nat) where
  v : Nat → Nat
  owner : Nat → Nat
  lane : Nat → Nat
  size : Nat → Nat
  x : Nat → Nat
  place : Matrix
  flag : Matrix
  valid : ∀ j, j < m → v j < V
  laneLt : ∀ j, j < m → lane j < size j
  work : ∀ j, j < m → size j * x j = Q
  stop : ∀ i j, i < m → j < m → place i j + flag i j ≤ size j
  order : ∀ i k j, i < k → k < m → j < m → place i j + flag i j ≤ place k j
  cost : ∀ i j, i < m → j < m → p i j ≤ flag i j * x j + 1
  bits : ∀ i j, i < m → j < m → flag i j ≤ 1
  targets : ∀ i j, i < m → j < m → 0 < p i j →
    (flag i j = 1 ∧ owner i = v j) ∨ (flag i j = 0 ∧ edge (v j) (owner i))
  same : ∀ i j l, i < m → j < l → l < m → flag i j = 1 → flag i l = 1 →
    place i j = place i l ∧ x j = x l ∧ lane j ≠ lane l

variable {p : Matrix} {edge : Nat → Nat → Prop} {m V Q A : Nat}

def Colored (edge : Nat → Nat → Prop) (V A : Nat) :=
  ∃ c : Nat → Nat, (∀ v, v < V → c v < A) ∧
    (∀ u v, u < V → v < V → edge u v → c u ≠ c v)

theorem lemma3 (B : Blocks p edge m V Q) (ok : Colored edge V A) :
    Sched p m (2*A*Q + m^2) := by
  obtain ⟨c, valid, diff⟩ := ok
  let base := fun j => c (B.v j)*(2*Q)
  let a := fun i j => base j + (B.lane j + B.place i j)*B.x j
  let b := fun i j => B.flag i j * B.x j
  have finish : ∀ i j, a i j + b i j =
      base j + (B.lane j + B.place i j + B.flag i j)*B.x j := by
    intro i j
    dsimp only [a, b]
    rw [Nat.add_mul (B.lane j + B.place i j), Nat.add_assoc]
  have bound : ∀ i j, i < m → j < m →
      a i j + b i j ≤ (c (B.v j)+1)*(2*Q) := by
    intro i j hi hj
    have := B.stop i j hi hj
    have := B.laneLt j hj
    have hh := Nat.mul_le_mul_right (B.x j)
      (show B.lane j + B.place i j + B.flag i j ≤ B.size j + B.size j by omega)
    rw [Nat.add_mul (B.size j), B.work j hj] at hh
    rw [finish, Nat.succ_mul]
    unfold base
    omega
  refine insert_units (a:=a) (b:=b) ?_ B.cost ?_ ?_
  · intro i j hi hj
    have hv := valid _ (B.valid j hj)
    have hh := Nat.mul_le_mul_right (2*Q) (show c (B.v j)+1 ≤ A from hv)
    rw [show 2*A*Q = A*(2*Q) by ac_rfl]
    exact Nat.le_trans (bound i j hi hj) hh
  · intro i k j hik hk hj
    have := B.order i k j hik hk hj
    rw [finish]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · intro i j l hi hjl hl hp hq
    have hj : j < m := by omega
    rcases Nat.lt_trichotomy (c (B.v j)) (c (B.v l)) with lt | eq | gt
    · left
      exact Nat.le_trans (bound i j hi hj)
        (Nat.le_trans (Nat.mul_le_mul_right (2*Q) lt) (Nat.le_add_right _ _))
    · have same : base j = base l := by unfold base; rw [eq]
      rcases B.targets i j hi hj hp with ⟨fj,oj⟩ | ⟨fj,ej⟩ <;>
        rcases B.targets i l hi hl hq with ⟨fl,ol⟩ | ⟨fl,el⟩
      · obtain ⟨pl,xx,ne⟩ := B.same i j l hi hjl hl fj fl
        rw [finish, finish, same, pl, xx]
        dsimp only [a]
        rw [same, pl, xx]
        rcases Nat.lt_or_gt_of_ne ne with left | right
        · exact Or.inl (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
        · exact Or.inr (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      · rw [oj] at el
        exact False.elim (diff _ _ (B.valid _ hl) (B.valid _ hj) el eq.symm)
      · rw [ol] at ej
        exact False.elim (diff _ _ (B.valid _ hj) (B.valid _ hl) ej eq)
      · simp only [b, fj, fl, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_total _ _
    · right
      exact Nat.le_trans (bound i l hi hl)
        (Nat.le_trans (Nat.mul_le_mul_right (2*Q) gt) (Nat.le_add_right _ _))

end FlowShop.Colorable
