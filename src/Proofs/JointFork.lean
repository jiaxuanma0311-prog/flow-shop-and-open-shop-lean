import JointTerminal
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace
noncomputable section
variable {T : ℕ} {X : Type}

/-- Information of the two grouped mixtures M_i. -/
def mixJ (c : Config) (θ : ℝ) (e : Law (Clock T))
    (p q : Clock T → Law (Trace X T)) (h : Bin T) : ℝ :=
  let ρ := 1/(1+2*c.β)
  let u := law e h
  let x := lhs e p h
  let y := rhs e p q h c
  (∑ i, fork (x i+(1-θ)*(u i-x i))
    (y i+(1-θ)*ρ*((1-2*c.β)*u i+2*c.β*x i-y i)))/2

theorem mix_bound_at (c : Config) (small : c.β ≤ 1/4) {θ : ℝ}
    (tp : 0 < θ) (th : θ ≤ 1/4) (e : Law (Clock T))
    (p q : Clock T → Law (Trace X T)) (h : Bin T) (flag : Bool) :
    mixJ c θ e p q h ≤
      θ * dist h (finish e p) (finish (right c small e p) q) +
      8*(c.β^2/θ)*(dist h e (finish e (fun t => correct c flag t (branch c t (p t) q))) + 6*c.η) := by
  let ρ := 1/(1+2*c.β)
  have pos : 0 < 1+2*c.β := by linarith [c.lo]
  have rel : (1+2*c.β)*ρ = 1 := by unfold ρ; field_simp
  have lo : 1/2 ≤ ρ := by unfold ρ; rw [le_div_iff₀ pos]; linarith
  have hi : ρ ≤ 1 := by unfold ρ; rw [div_le_iff₀ pos]; linarith [c.lo]
  let u := law e h
  let x := lhs e p h
  let y := rhs e p q h c
  let r := parent e p q h c flag
  have pt (i : Clock T) :
      fork (x i+(1-θ)*(u i-x i)) (y i+(1-θ)*ρ*((1-2*c.β)*u i+2*c.β*x i-y i)) ≤
      2*θ*χ (x i) (y i)+(16*c.β^2/θ)*(χ (u i) (r i)+3*|(x i+y i)/2-r i|) := by
    have a : 0 ≤ u i := law_nn _ _ _
    have b : 0 ≤ x i := end_nn _ _ _ _
    have d : 0 ≤ y i := rhs_nn _ _ _ _ _ _
    have m := χ_lipschitz a (show 0 ≤ (x i+y i)/2 by positivity) a
      (show 0 ≤ r i from end_nn _ _ _ _)
    rw [sub_self,abs_zero,zero_add] at m
    exact (information a b d rel c.lo (by linarith) lo hi tp th).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left m (by positivity)))
  have right_eq : law (finish (right c small e p) q) h = y := by
    rw [end_eq]
    exact funext fun _ => right_E _ _ _ _ _
  have l := sum_le_sum (s:=univ) (fun i _ => pt i)
  simp only [sum_add_distrib,←mul_sum] at l
  have err : ∑ i, |(x i+y i)/2-r i| ≤ 2*c.η := eq08 e p q h c flag
  unfold dist distance
  rw [right_eq,end_eq,end_eq]
  change (∑ i, fork (x i+(1-θ)*(u i-x i)) (y i+(1-θ)*ρ*((1-2*c.β)*u i+2*c.β*x i-y i)))/2 ≤
    θ*(∑ i, χ (x i) (y i)) + 8*(c.β^2/θ)*((∑ i, χ (u i) (r i))+6*c.η)
  rw [mul_div_assoc (16:ℝ)] at l
  linarith only [l,mul_le_mul_of_nonneg_left err (show 0 ≤ c.β^2/θ by positivity)]
end
end FlowShop.CurrentPaths.Joint.Endpoints
