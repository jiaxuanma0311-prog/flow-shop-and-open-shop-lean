import JointExit
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace
noncomputable section
variable {T : ℕ} {X Z : Type} [Fintype Z] [DecidableEq Z]
    (e : Law (Clock T)) (p q : Clock T → Law (Trace X T))
    (h : Clock T → Z) (c : Config) (flag : Bool)

/-- Law of the right exit, including the possibility of first
traversing the complete corrected left child. -/
def rhs (i : Z) := e.E (rightIn c p (after q (ind h i)))
def lhs (i : Z) := endLaw e p h i
def parent (i : Z) := endLaw e (fun t => correct c flag t (branch c t (p t) q)) h i

omit [Fintype Z] in
theorem rhs_nn (i : Z) : 0 ≤ rhs e p q h c i := by
  have z : 0 ≤ 1-2*c.β := by linarith [c.hi]
  unfold rhs rightIn
  rw [Law.plus,Law.scale,Law.scale]
  have v : 0 ≤ e.E (after p (after q (ind h i))) := by
    have a := end_nn (e.bind (fun t => (p t).map Trace.out)) q h i
    rw [endLaw,Law.bindE] at a
    exact a
  exact add_nonneg (mul_nonneg z (end_nn e q h i)) (mul_nonneg (by linarith [c.lo]) v)

omit [Fintype Z] in
theorem entry (i : Z) :
    e.E (rightIn c p (ind h i)) =
    (1-2*c.β)*e.E (ind h i) + 2*c.β * lhs e p h i := by
  unfold rightIn lhs endLaw
  rw [Law.plus,Law.scale,Law.scale]

theorem eq08 :
    ∑ i, |(lhs e p h i + rhs e p q h c i)/2-parent e p q h c flag i| ≤ 2*c.η := by
  let b := fun t => branch c t (p t) q
  have split (i) : endLaw e b h i = (lhs e p h i + rhs e p q h c i)/2 := by
    have exactE : after b (ind h i) = fun t =>
        1/2*(after p (ind h i) t + rightIn c p (after q (ind h i)) t) := by
      funext t
      change (branch c t (p t) q).E _ = _
      rw [last_child]
      ring
    rw [endLaw,exactE,Law.scale,Law.plus]
    unfold lhs endLaw rhs
    ring
  have v := reset_L1 e b h c flag
  dsimp only at v
  simp only [split] at v
  simp_rw [abs_sub_comm ((lhs e p h _ + rhs e p q h c _)/2)]
  exact v

def distance (x y : Z → ℝ) := ∑ i, χ (x i) (y i)
theorem contraction :
    let u := fun i => e.E (ind h i)
    let v := fun i => e.E (rightIn c p (ind h i))
    let x := lhs e p h
    let y := rhs e p q h c
    let r := parent e p q h c flag
    (distance u x + distance v y)/2 ≤
      (1-c.β/4)*distance u r + 3*distance x y + 6*c.η := by
  intro u v x y r
  have point (i) : (χ (u i) (x i) + χ (v i) (y i))/2 ≤
      (1-c.β/4)*χ (u i) (r i) + 3*χ (x i) (y i) + 3*|(x i+y i)/2-r i| := by
    have un : 0 ≤ u i := by
      unfold u
      rw [← e.constE 0]
      apply Law.mono
      intro a
      simp only [ind]; split <;> norm_num
    unfold v
    rw [entry]
    exact contract_corrected un (end_nn e p h i) (rhs_nn e p q h c i)
      (end_nn _ _ _ _) c.lo (by linarith [c.hi])
  have z := sum_le_sum (s:=univ) (fun i _ => point i)
  simp only [div_eq_mul_inv,sum_add_distrib,← mul_sum,← sum_mul] at z
  have err : ∑ i, |(x i + y i)*2⁻¹-r i| ≤ 2*c.η := by
    simp only [← div_eq_mul_inv]; exact eq08 e p q h c flag
  unfold distance
  linarith
end
end FlowShop.CurrentPaths.Joint.Endpoints

