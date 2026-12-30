import JobShop.DenseMean
import JobShop.AssignPrefix

/-! Transfer the fixed-graph test from the uniform product to the actual allocation. -/
noncomputable section
namespace JS.Dense
open Finset
open scoped Classical

variable {R J B V : Type} {d n D M : ℕ}

def table (ord : R → List B) (owner : R → Word J d) (holder : B → Word J d)
    (n : ℕ) (r : R) : Row J d n :=
  (owner r, fun i => if h : i.val < (ord r).length then holder (ord r)[i.val] else owner r)

theorem table_eq {ord : R → List B} (owner : R → Word J d) (holder : B → Word J d)
    {r : R} (hr : (ord r).length = n) :
    owner r :: (ord r).map holder =
    (table ord owner holder n r).1 :: List.ofFn (table ord owner holder n r).2 := by
  subst n
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    rw [List.length_map] at hi
    simp [table, hi]

theorem allocated_bound [Fintype J] (s : Finset R) (w : R → Row J d n) (K : ℝ)
    (hd : ∀ x, ((s.filter fun r => w r = x).card : ℝ) ≤ K / (Fintype.card (Row J d n) : ℝ))
    (f : Row J d n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ r ∈ s, f (w r) ≤ K * avg f := by
  rw [← sum_fiberwise s w (fun r => f (w r))]
  calc
    _ ≤ ∑ x, K / (Fintype.card (Row J d n) : ℝ) * f x := by
      apply sum_le_sum
      intro x _
      calc
        _ = ∑ _r ∈ s.filter (fun r => w r = x), f x :=
          sum_congr rfl (fun _ hr => congrArg _ (mem_filter.mp hr).2)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hd x) (hf x)
    _ = K * avg f := by rw [← mul_sum, div_mul_eq_mul_div, avg, mul_div_assoc]

variable [Fintype J] [Nonempty J] [Fintype R]

/-- All rows of one length and all high-degree left vertices. -/
theorem one_length (ord : R → List B) (owner : R → Word J d) (holder : B → Word J d)
    (Y : J → Finset J) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hU : a * Fintype.card J ≤ ((large Y a).card : ℝ))
    (hd : 0 < D) (hn : n ≤ 5)
    (bal : JS.Assign.Balanced M (8*D) (fun r => owner r :: (ord r).map holder)) :
    (∑ u ∈ large Y a, ∑ r ∈ univ.filter (fun r => (ord r).length = n),
      mark (¬ Success Y u (table ord owner holder n r))) ≤
    ((27 * (8*D) : ℕ) : ℝ)^6 * M * (((large Y a).card : ℝ) * failure a d) := by
  let S := univ.filter (fun r => (ord r).length = n)
  let K := ((27 * (8*D) : ℕ) : ℝ)^6 * M
  have hden := JS.Assign.density bal hd hn S (table ord owner holder n)
    (fun _ hr => table_eq owner holder (mem_filter.mp hr).2)
  calc
    _ ≤ ∑ u ∈ large Y a, K * avg (fun w : Row J d n => mark (¬ Success Y u w)) :=
      sum_le_sum (fun u _ => allocated_bound S _ K hden
        (fun w => mark (¬ Success Y u w)) (fun _ => mark_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (row_failure Y d n ha ha1 hn hU) (by positivity)

variable [Nonempty V]

def recover (Y : J → Finset J) (holder : B → Word J d) (right : B → J → V) (u : J) (b : B) : V :=
  if h : ∃ x, First (Y u) (holder b) x then right b h.choose else Classical.arbitrary V

omit [Nonempty J] in
lemma recover_first (Y : J → Finset J) (holder : B → Word J d) (right : B → J → V)
    (u : J) (b : B) (x : J) (h : First (Y u) (holder b) x) :
    recover Y holder right u b = right b x := by
  have he : ∃ x, First (Y u) (holder b) x := ⟨x,h⟩
  rw [recover, dif_pos he, first_unique he.choose_spec h]

/- A single bit assignment is used for all rows, even when lists or indices repeat. -/
omit [Nonempty J] [Fintype R] in
lemma recover_sat (ord : R → List B) (owner : R → Word J d) (holder : B → Word J d)
    (Y : J → Finset J) (sat : R → (B → V) → Prop)
    (left : R → J → B → V) (right : B → J → V)
    (hloc : ∀ r z z', (∀ b ∈ ord r, z b = z' b) → (sat r z ↔ sat r z'))
    (hleft : ∀ r t, sat r (left r (owner r t)))
    (hmatch : ∀ r b, b ∈ ord r → ∀ i t,
      holder b i ∈ Y (owner r t) → left r (owner r t) b = right b (holder b i))
    (u : J) (r : R) (hn : (ord r).length = n)
    (hs : Success Y u (table ord owner holder n r)) :
    sat r (recover Y holder right u) := by
  subst n
  obtain ⟨x, hx, t, ht⟩ := hs
  apply (hloc r (left r (owner r t)) _ _).mp (hleft r t)
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
  have hfirst : First (Y u) (holder ((ord r).get i)) (x i) := by
    simpa [table] using hx i
  rw [recover_first Y holder right u _ _ hfirst]
  obtain ⟨j, hj, _⟩ := hfirst
  rw [← hj]
  apply hmatch _ _ (List.get_mem _ _) _ _
  rw [hj]
  exact mem_common.mp ht i

/-- Lemma 6, for a fixed allocation and arbitrary candidates.
The graph is represented by the right neighbourhood Y of each left job. -/
theorem lem06 (ord : R → List B) (owner : R → Word J d) (holder : B → Word J d)
    (Y : J → Finset J) (sat : R → (B → V) → Prop)
    (left : R → J → B → V) (right : B → J → V)
    {θ γ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hM : 0 < M) (hD : 0 < D)
    (hd : 5 * ((27 * (8*D) : ℕ) : ℝ)^6 * failure (θ/2) d < γ)
    (hlen : ∀ r, (ord r).length ∈ Icc 1 5)
    (bal : JS.Assign.Balanced M (8*D) (fun r => owner r :: (ord r).map holder))
    (hloc : ∀ r z z', (∀ b ∈ ord r, z b = z' b) → (sat r z ↔ sat r z'))
    (hleft : ∀ r t, sat r (left r (owner r t)))
    (hmatch : ∀ r b, b ∈ ord r → ∀ i t,
      holder b i ∈ Y (owner r t) → left r (owner r t) b = right b (holder b i))
    (hno : ∀ z, γ * M ≤ ((univ.filter fun r => ¬sat r z).card : ℝ)) :
    (∑ u, ((Y u).card : ℝ)) < θ * (Fintype.card J : ℝ)^2 := by
  by_contra! he
  let a := θ/2
  let U := large Y a
  let K := ((27 * (8*D) : ℕ) : ℝ)^6
  let bad (u : J) (r : R) := mark (¬ sat r (recover Y holder right u))
  let S (n : ℕ) := univ.filter (fun r => (ord r).length = n)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := by unfold a; linarith
  have hU : a * Fintype.card J ≤ (U.card : ℝ) := by
    apply many_large Y ha
    rwa [show 2*a=θ by unfold a; ring]
  have hUpos : 0 < (U.card : ℝ) := lt_of_lt_of_le (by positivity) hU
  have step (n : ℕ) (hn : n ∈ Icc 1 5) :
      (∑ u ∈ U, ∑ r ∈ S n, bad u r) ≤ K * M * (U.card * failure a d) := by
    apply le_trans _ (one_length ord owner holder Y ha ha1 hU hD (mem_Icc.mp hn).2 bal)
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro r hr
    by_cases hs : Success Y u (table ord owner holder n r)
    · have hx := recover_sat ord owner holder Y sat left right hloc hleft hmatch
        u r (mem_filter.mp hr).2 hs
      unfold bad
      rw [mark_false (not_not.mpr hx)]
      exact mark_nonneg _
    · rw [mark_true hs]
      exact mark_le _
  apply (lt_irrefl ((U.card : ℝ) * (γ*M)))
  calc
    _ = ∑ _u ∈ U, γ*M := by simp
    _ ≤ ∑ u ∈ U, ∑ r, bad u r := by
      apply sum_le_sum
      intro u _
      unfold bad
      rw [mark_sum univ (fun r => ¬sat r (recover Y holder right u))]
      exact hno _
    _ = ∑ u ∈ U, ∑ n ∈ Icc 1 5, ∑ r ∈ S n, bad u r := by
      apply sum_congr rfl
      intro u _
      exact (sum_fiberwise_of_maps_to
        (g := fun r => (ord r).length) (fun r _ => hlen r) (bad u)).symm
    _ = ∑ n ∈ Icc 1 5, ∑ u ∈ U, ∑ r ∈ S n, bad u r := sum_comm
    _ ≤ ∑ _n ∈ Icc (1 : ℕ) 5, K * M * (U.card * failure a d) := sum_le_sum step
    _ = (U.card : ℝ) * ((5 * K * failure a d)*M) := by
      rw [sum_const, nsmul_eq_mul, show (Icc (1 : ℕ) 5).card = 5 by decide]
      push_cast
      ring
    _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hd (by positivity)) hUpos

end JS.Dense
