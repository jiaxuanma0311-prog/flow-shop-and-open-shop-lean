import JointReference
import JointInformation
namespace FlowShop.CurrentPaths.Joint.Family.Generator
open Finset Real Records Table Endpoints Forest Reveal
noncomputable section
variable {I U K : Type} [Fintype K] {d L P : ℕ} {θ : ℝ}

theorem correction_budget (hp : 2 ≤ P) (hd : d ≤ P^2) :
    6*(1/(P:ℝ)^100)*d ≤ 1 := by
  have p : (0:ℝ) < P := by positivity
  have q : 6*d ≤ P^100 := calc
    _ ≤ P^3 * P^2 := Nat.mul_le_mul
      (le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left hp 3)) hd
    _ ≤ P^100 := by rw [←pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have cast : 6*(d:ℝ) ≤ (P:ℝ)^100 := by exact_mod_cast q
  rw [← mul_div_assoc, mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact cast

/-- Compute the recurrence, limiting scale, product comparison, and costs at
each fork from the joint traversal. The grouped potential, replacement of
exits, coarse information, and overlap still have to be bounded. -/
def measured (g : Generator (2^d) L P I U) (A : Finset (ℕ × ℕ)) (sel : K → I)
    (hd : g.d = d) (lab : g.label = Forest.index d) (hp : 2 ≤ P)
    (len : 1 ≤ L) (depth : d ≤ P^2) (eta : g.c.η = 1/(P:ℝ)^100)
    (bp : 0 < g.c.β) (small : g.c.β ≤ 1/4)
    (tp : 0 < θ) (sq : θ^2 = g.c.β) (tiny : 3*(776*θ) ≤ 1/2)
    (short : (A.card:ℝ)/(↑(2^d:ℕ):ℝ) < cap g.c g.j)
    (r : ℕ) (f c : K → Reveal (Cell (2^d) (L*P)))
    (ff : ∀ k, full (f k)) (fc : ∀ k, full (c k)) (rf : ∀ k, Refines (f k) (c k))
    (ok : ∀ k, Reveal.fair (product (cap g.c g.j)) (f k))
    (B H : ℝ)
    (grouping : ∀ k, let a := g.sample A (sel k)
      (∑ z, Occupancy.charge a z) ≤ B + J a small θ (scale a r))
    (replace : ∀ k, let a := g.sample A (sel k)
      C a small (scale a (r+rounds g.c.β P)) ≤ 8*charge a.F (f k)+3)
    (coarse : ∀ k, charge (g.sample A (sel k)).F (c k) ≤ H)
    (overlap : √(P:ℝ) * (∑ k, G (f k) (c k) (refLaw A (cap g.c g.j))) ≤ (Fintype.card K:ℝ)) :
    Scales (fun k => g.sample A (sel k)) (refLaw A (cap g.c g.j)) := by
  have jp : 0 < (2:ℕ)^d := by positivity
  have sp := Forest.positive g.c g.j
  have th : θ ≤ 1/4 := by linarith
  have cost : 6*g.c.η*g.d ≤ 1 := by rw [hd,eta]; exact correction_budget hp depth
  let a := fun k => g.sample A (sel k)
  let n := rounds g.c.β P
  refine {
    q₀ := product (cap g.c g.j)
    pos := product_pos jp sp
    norm := product_norm jp sp
    z := √(P:ℝ)
    zp := by positivity
    ratio := product_ratio A jp sp (by omega) len g.enough
    f := f
    c := c
    ff := ff
    fc := fc
    rf := rf
    ok := ok
    A := log 2+1+B+8
    H := H
    E := 3
    en := by norm_num
    β := g.c.β
    θ := θ
    bp := bp
    bu := by linarith
    tp := tp
    sq := sq
    small := tiny
    C := fun k => C (a k) small (scale (a k) (r+n))
    cn := fun k => (avg_bounds (a k) small _).2.2
    Y := fun k i => Y (a k) small (scale (a k) (r+i))
    n := n
    step := ?_
    tail := fun k => terminal (a k) small bp hp (hd.le.trans depth) _
    replace := replace
    coarse := coarse
    potential := ?_
    overlap := overlap }
  · intro k i hi
    refine (schedule (a k) small r n i hi).trans ?_
    exact add_le_add (add_le_add (by change 2+6*g.c.η*g.d ≤ (3:ℝ); linarith) le_rfl) le_rfl
  · intro k
    have high : g.c.β^2/θ ≤ 1 := by
      rw [div_le_iff₀ tp,←sq,pow_two (θ^2)]
      nlinarith [mul_le_mul_of_nonneg_right (show θ^2 ≤ 1 by nlinarith) (sq_nonneg θ)]
    have corr : 8*(g.c.β^2/θ)*(6*g.c.η*g.d) ≤ 8 :=
      by linarith [mul_le_mul_of_nonneg_right high (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) g.c.nn) (Nat.cast_nonneg g.d))]
    have mix := avg_info (a k) small tp th (scale (a k) r) (scale (a k) (r+n))
      (fun _ => nest (Nat.sub_le_sub_left (by omega) _))
    change J (a k) small θ (scale (a k) r) ≤
      θ*C (a k) small (scale (a k) (r+n)) +
      8*(g.c.β^2/θ)*(Y (a k) small (scale (a k) r)+6*g.c.η*g.d) at mix
    have h := g.start_estimate hd lab A (sel k) short
    refine h.trans ?_
    have step := grouping k
    dsimp only at step
    simp only [Nat.add_zero]
    unfold a at mix ⊢
    linarith only [mix,corr,step]
end
end FlowShop.CurrentPaths.Joint.Family.Generator
