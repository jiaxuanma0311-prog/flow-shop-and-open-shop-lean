import JointExpected
namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset
noncomputable section
variable {T : ℕ} {c : Config} {d j a : ℕ} {w : Word} {b : ℕ → Bool}
    {step : Word → Clock T → Clock T} {L : ℝ} {V : Clock T → ℝ} {h : Bin T}
    {u : Test T} {e : Law (Clock T)}

def test (d : ℕ) (w : Word) (f : Clock T → ℝ) : Test T :=
  fun x t => if idx x < (2*idx w+1)*2^d then f t else 1-f t
theorem sides (d : ℕ) (w : Word) (f : Clock T → ℝ) (i : Bool)
    (z : (uniform d (w++[i])).Ω) :
    test d w f ((uniform d (w++[i])).read z) = if i then (fun t => 1-f t) else f := by
  obtain ⟨l,r⟩ := interval d (w++[i]) z
  rw [idx_append] at l r
  cases i
  · simp only [Bool.toNat_false,add_zero] at r
    funext t
    simp [test,r]
  · simp only [Bool.toNat_true] at l
    funext t
    simp [test,not_lt_of_ge l]

theorem mean_test (d : ℕ) (w : Word) (f : Clock T → ℝ) (t : Clock T) :
    (uniform (d+1) w).E (fun x => test d w f x t) = 1/2 := by
  rw [uniform,fairE]
  simp only [Law.E,sides,Bool.false_eq_true,↓reduceIte,← sum_mul,Law.one]
  ring

theorem two (d : ℕ) (w : Word) (f : Clock T → ℝ) (h : Bin T) (u : Test T) :
    gain u (d+1) w (fun x t => test d w f x (h t)) =
      (gain u d (w++[false]) (fun _ t => f (h t))+
        gain u d (w++[true]) (fun _ t => 1-f (h t)))/2 := by
  rw [halves]
  simp only [gain,Law.E,sides,Bool.false_eq_true,↓reduceIte]

theorem compare (adv : ∀ x t, t ≤ step x t) (mono : Monotone V)
    (hit : Detect V h (Forest.cap c (j+1)*L)) (lp : 0 < L)
    (small : c.β ≤ 1/4)
    (below : Below u (d+1) w (emit step (grow c b (d+1) (j+1) w a) e) (Forest.cap c (j+1))) :
    ∑ i, |marked u d (w++[false]) h i - marked u d (w++[true]) h i| ≤
      4*(Endpoints.budget u (d+1) w + bill V step (grow c b (d+1) (j+1) w a) e + 2/L) := by
  let d₀ := Endpoints.budget u (d+1) w + bill V step (grow c b (d+1) (j+1) w a) e + 2/L
  change _ ≤ 4*d₀
  rw [show 4*d₀=2*(2*d₀) by ring]
  apply l1_test _ _ (norm_marked _ _ _ _) (norm_marked _ _ _ _)
  intro f hn hu
  have l := smooth adv mono hit lp (test d w f)
    (by intro x t;unfold test;split;exact hn _;linarith [hu t])
    (by intro x t;unfold test;split;exact hu _;linarith [hn t]) (mean_test d w f) below
  rw [two] at l
  obtain ⟨left,rgt⟩ := next_below small below
  have a₁ := nonnegative _ _ _ _ _ _ adv left
  have a₂ := nonnegative _ _ _ _ _ _ adv rgt
  have star := mark_test u d (w++[true]) h (fun i => 1-f i)
  have z := mul_le_of_le_one_right a₁ (hu (h (Fin.last (T+1))))
  have z' := mul_le_of_le_one_right a₂ (sub_le_self 1 (hn (h (Fin.last (T+1)))))
  simp only [sub_mul,one_mul,sum_sub_distrib,norm_marked] at star
  rw [mark_test]
  unfold d₀
  rw [split_budget]
  linarith only [star,l,z,z']
end
end FlowShop.CurrentPaths.Joint.Cross
