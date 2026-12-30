import Batching

/-!
Section 2, Lemma 1. Bound the normalized maximum window load by a
universal constant. The integer b d is the rational value in the paper
multiplied by an arbitrary common denominator R.
-/
namespace FlowShop.Batching

def threshold (d : Nat) := 198 * d^4 * 2^((d+1)/2)
def G : Nat := 796 * 32^6

theorem polynomial_bound (d : Nat) : d^6 ≤ 32^6 * 2^(d/2) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases small : d ≤ 32
    · exact Nat.le_trans (Nat.pow_le_pow_left small 6)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    let k := d-2
    have eq : d/2 = k/2+1 := by unfold k; omega
    have h := ih k (by unfold k; omega)
    have a := Nat.pow_le_pow_left (show 10*d ≤ 11*k by unfold k; omega) 6
    rw [Nat.mul_pow, Nat.mul_pow] at a
    rw [eq, Nat.pow_succ 2 (k/2)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10^6 by decide)
    calc
      10^6 * d^6 ≤ 11^6 * k^6 := a
      _ ≤ (10^6 * 2) * (32^6 * 2^(k/2)) := Nat.mul_le_mul (by decide) h
      _ = _ := by ac_rfl

theorem error_bound (d : Nat) (hd : 0 < d) :
    d^2 * (4 * (threshold d + 1)) ≤ 2^d * G := by
  have pos : 1 ≤ d^4 * 2^((d+1)/2) :=
    Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos (by decide))
  have cmp : threshold d + 1 ≤ 199 * (d^4 * 2^((d+1)/2)) := by
    unfold threshold
    rw [Nat.mul_assoc]
    omega
  calc
    _ ≤ d^2 * (4 * (199 * (d^4 * 2^((d+1)/2)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cmp)
    _ = 796 * (d^6 * 2^((d+1)/2)) := by
      change _ = (4*199) * (d^(2+4) * _)
      rw [Nat.pow_add d 2 4]
      ac_rfl
    _ ≤ 796 * ((32^6 * 2^(d/2)) * 2^((d+1)/2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (polynomial_bound d))
    _ = _ := by
      rw [Nat.mul_assoc (32^6), ← Nat.pow_add, show d/2+(d+1)/2 = d by omega]
      unfold G
      ac_rfl

def Recurrence (b : Nat → Nat) (R d : Nat) : Prop :=
  2^d * (d^2 * b (d-1)) ≤ 2^d * ((d^2+1) * b d) +
    d^2 * (4 * (threshold d + 1)) * R

theorem shifted_step {b : Nat → Nat} {R d : Nat} (hd : 0 < d)
    (h : Recurrence b R d) :
    d^2 * (b (d-1) + G*R) ≤ (d^2+1) * (b d + G*R) := by
  have h' : d^2 * b (d-1) ≤ (d^2+1) * b d + G*R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by exact Nat.pow_pos (by decide))
    rw [Nat.mul_add, ← Nat.mul_assoc (2^d) G R]
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ (error_bound d hd)) _)
  rw [Nat.mul_add, Nat.mul_add (d^2+1), Nat.succ_mul (d^2) (G*R)]
  omega

theorem product_step {d x y C : Nat} (hd : 2 ≤ d)
    (prev : d*y ≤ (d+1)*C) (step : d^2*x ≤ (d^2+1)*y) :
    (d-1)*x ≤ d*C := by
  have poly : (d-1)*(d^2+1)*(d+1) ≤ d^2*d*d := by
    obtain ⟨k, eq⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
    rw [eq, Nat.add_sub_cancel]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d*d^2 by
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  calc
    _ = (d-1)*d*(d^2*x) := by ac_rfl
    _ ≤ (d-1)*d*((d^2+1)*y) := Nat.mul_le_mul_left _ step
    _ = (d-1)*(d^2+1)*(d*y) := by ac_rfl
    _ ≤ (d-1)*(d^2+1)*((d+1)*C) := Nat.mul_le_mul_left _ prev
    _ = ((d-1)*(d^2+1)*(d+1))*C := by ac_rfl
    _ ≤ (d^2*d*d)*C := Nat.mul_le_mul_right _ poly
    _ = _ := by ac_rfl

/-- The potential at level d is d/(d+1) times the shifted load.
    The d = 1 step costs a final factor 2. -/
theorem window_bound {b : Nat → Nat} {R n : Nat} (base : b n ≤ R)
    (step : ∀ d, 0 < d → d ≤ n → Recurrence b R d) :
    b 0 ≤ (4*(G+1))*R := by
  have aux : ∀ k, k ≤ n → n-k > 0 →
      (n-k) * (b (n-k)+G*R) ≤ (n-k+1) * ((G+1)*R) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      rw [Nat.sub_zero, Nat.succ_mul G R]
      exact Nat.mul_le_mul (by omega) (by omega)
    | succ k ih =>
      intro hk hp
      have h := product_step (show 2 ≤ n-k by omega)
        (ih (by omega) (by omega)) (shifted_step (by omega)
          (step (n-k) (by omega) (by omega)))
      rw [show n-k-1 = n-(k+1) by omega] at h
      rw [show n-(k+1)+1 = n-k by omega]
      exact h
  rw [Nat.mul_assoc]
  by_cases hn : n = 0
  · subst n
    rw [Nat.succ_mul G R]
    omega
  · have end1 := aux (n-1) (by omega) (by omega)
    rw [show n-(n-1) = 1 by omega, Nat.one_mul] at end1
    have end0 := shifted_step (by decide) (step 1 (by decide) (by omega))
    simp only [Nat.one_pow, Nat.one_mul, Nat.sub_self] at end0
    omega

#print axioms window_bound

/-- Four unsigned loads around the window attaining the post-shift
    maximum. l and r are the two adjacent half-windows. -/
def WindowStep (b : Nat → Nat) (R d : Nat) : Prop :=
  ∃ lp lm rp rm : Nat,
    lp + lm + rp + rm ≤ 2^d * b d ∧
    2^(d-1) * b (d-1) ≤ lp + rm ∧
    d^2*lp ≤ d^2*lm + (lp+lm) + d^2*(2*(threshold d+1))*R ∧
    d^2*rm ≤ d^2*rp + (rp+rm) + d^2*(2*(threshold d+1))*R

theorem two_windows {b : Nat → Nat} {R d : Nat} (hd : 0 < d)
    (step : WindowStep b R d) : Recurrence b R d := by
  obtain ⟨lp,lm,rp,rm,joint,post,left,right⟩ := step
  have bound : 2 * (d^2 * (lp+rm)) ≤ (d^2+1) * (lp+lm+rp+rm) +
      d^2 * (4*(threshold d+1))*R := by
    have eq : d^2 * (4*(threshold d+1))*R = 2*(d^2*(2*(threshold d+1))*R) := by
      change d^2 * ((2*2)*(threshold d+1))*R = _
      ac_rfl
    rw [eq, Nat.succ_mul (d^2) (lp+lm+rp+rm)]
    simp only [Nat.mul_add] at *
    omega
  have pw : 2^d = 2^(d-1)*2 := by
    rw [← Nat.pow_succ, show (d-1).succ = d by omega]
  unfold Recurrence
  calc
    _ = 2 * (d^2 * (2^(d-1) * b (d-1))) := by rw [pw]; ac_rfl
    _ ≤ 2 * (d^2 * (lp+rm)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ post)
    _ ≤ _ := Nat.le_trans bound (Nat.add_le_add_right
      (Nat.le_trans (Nat.mul_le_mul_left _ joint) (Nat.le_of_eq (by ac_rfl))) _)

theorem batch_bound {b : Nat → Nat} {R n left right mass : Nat} (base : b n ≤ R)
    (steps : ∀ d, 0 < d → d ≤ n → WindowStep b R d)
    (lo : left ≤ b 0) (hi : right ≤ b 0) (cover : mass ≤ left + right) :
    mass ≤ (8*(G+1))*R := by
  have h := window_bound base (fun d hd hn => two_windows hd (steps d hd hn))
  rw [Nat.mul_assoc] at h ⊢
  omega

#print axioms batch_bound

end FlowShop.Batching
