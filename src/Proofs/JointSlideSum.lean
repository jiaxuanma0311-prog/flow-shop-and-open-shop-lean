import JointSliding
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset Real
noncomputable section
variable {D T : ℕ} {H L : Policy T} {s : ℝ}

theorem slide_sum (f : ℕ → ℝ) (m n : ℕ) {b : ℝ} (lo : ∀ i, 0 ≤ f i)
    (hi : ∀ i, f i ≤ b) : ∑ i ∈ range n, (f i-f (i+m)) ≤ m*b := by
  have a := sum_range_add f m n
  have c := sum_range_add f n m
  rw [Nat.add_comm m n] at a
  have bound := sum_le_sum (s:=range m) (fun i _ => hi i)
  simp only [sum_const,card_range,nsmul_eq_mul] at bound
  have pos : 0 ≤ ∑ i ∈ range m, f (n+i) := sum_nonneg (fun i _ => lo _)
  rw [sum_sub_distrib]
  simp only [Nat.add_comm m] at a
  linarith

theorem price (p : Weights (2^D) T) (pn : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (sp : 0 < s) {r : ℝ} (rp : 0 < r) (bd : ∀ i, p i ≤ r*product s i)
    (hn : Nested H) (n : ℕ) :
    0 ≤ allBits (index D) p H D n [] ∧ allBits (index D) p H D n [] ≤ log r := by
  obtain ⟨t,full,fair,eq⟩ := envelope p s hn n
  rw [eq]
  refine ⟨Reveal.charge_nn pn _,?_⟩
  have pos := product_pos (T:=T) (by positivity : 0 < 2^D) sp
  have h := Reveal.cost_bound p _ pn pos t fair
  rw [full,full,full,pt,product_norm (by positivity) sp,
    show term 1 1 = 0 by simp [term,FlowShop.Entropy.h],sub_zero] at h
  apply h.trans
  have localStep (i : Cell (2^D) T) : term (p i) (product s i) ≤ p i * log r := by
    rcases (pn i).eq_or_lt with z|z
    · simp [←z,term_zero]
    have q := log_le_log z (bd i)
    rw [log_mul rp.ne' (pos i).ne'] at q
    unfold term FlowShop.Entropy.h
    linarith [mul_le_mul_of_nonneg_left q z.le]
  exact (sum_le_sum (s:=univ) (fun i _ => localStep i)).trans_eq (by rw [←sum_mul,pt,one_mul])

theorem average {K : Type} [Fintype K] {j n m : ℕ} (a : K → Fin n) (inj : Function.Injective a)
    (p : Weights (2^D) T) (pn : ∀ i, 0 ≤ p i) (pt : ∑ i, p i = 1)
    (sp : 0 < s) {r : ℝ} (rp : 0 < r) (bd : ∀ i, p i ≤ r*product s i)
    (hn : Nested H) (extra : ∀ i, Coarsens (H (i+m)) (L i))
    (f : ∀ k, Order s H j (a k).val D) (g : ∀ k, Order s L j (a k).val D) :
    ∑ k, Reveal.G (f k).tree (g k).tree p ≤ m*log r := by
  let b (i : ℕ) := allBits (index D) p H D (j+i) []
  let delta (i : ℕ) := b i - b (i+m)
  have upper (k : K) : Reveal.G (f k).tree (g k).tree p ≤ delta (a k).val := by
    rw [Reveal.G,(f k).formula,(g k).formula]
    unfold delta b
    rw [← Nat.add_assoc]
    exact shift_gap _ p pn hn extra _ _ _ _
  apply (sum_le_sum (s:=univ) (fun k _ => upper k)).trans
  let u := fun k => (a k).val
  have ui : Function.Injective u := fun _ _ e => inj (Fin.ext e)
  rw [← sum_image (f:=delta) (g:=u) ui.injOn]
  have sub : univ.image u ⊆ range n := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (a k).isLt
  have nn (i) : 0 ≤ delta i :=
    sub_nonneg.mpr (decreasing _ p pn hn D [] (Nat.add_le_add_left (Nat.le_add_right i m) j))
  exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)).trans
    (slide_sum b m n (fun i => (price p pn pt sp rp bd hn (j+i)).1)
      (fun i => (price p pn pt sp rp bd hn (j+i)).2))
end
end FlowShop.CurrentPaths.Joint.Orders
