import T2.SlotsGrouping

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Forest Endpoints
variable {D : ℕ}

def predict (x y : Vector T) : Vector T := fun i => forecast (x i) (y i)
theorem predict_nn {x y : Vector T} (a : nn x) (b : nn y) : nn (predict x y) :=
  fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr sigma_hi) (a i)) (mul_nonneg sigma_lo (b i))

theorem grouped_coarse {x y e r s l m : Vector T}
    (a : nn x) (b : nn y) (c : nn e) (d : nn r)
    (u : nn s) (v : nn l) (w : nn m) {h g f : Bin T}
    (hg : Coarsens h g) (hf : Coarsens h f) :
    distAt χ h x y ≤
      64*(distAt h2 g x r + distAt h2 f y s + distAt h2 id l e +
        distAt h2 id m (predict e r)) +
      64*(distAt h2 h r l + distAt h2 h s m) := by
  have one (i : Clock T) := coarse_atom (pool_nn h a i) (pool_nn h b i)
    (pool_nn h c i) (pool_nn h d i) (pool h s i) (pool h l i) (pool h m i)
  have change (i : Clock T) : forecast (pool h e i) (pool h r i) = pool h (predict e r) i :=
    (pool_mix h e r (1-sigma) sigma i).symm
  have aux := sum_le_sum (s:=univ) fun i _ => one i
  simp only [change,sum_add_distrib,←mul_sum] at aux
  have hi : Coarsens h id := ⟨h,rfl⟩
  apply aux.trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (h2contract hg a d) (h2contract hf b u))
      (h2contract hi v c)) (h2contract hi w (predict_nn c d))) (by norm_num)) le_rfl

def early (P : ℕ) (Z E R : Profile T) : Fee := fun d j w =>
  distAt h2 (fine P (j-1)) (Z d (w++[false])) (R d (w++[false])) +
  distAt h2 (fine P j) (Z d (w++[true])) (R d (w++[true])) +
  distAt h2 id (E d (w++[false])) (E (d+1) w) +
  distAt h2 id (E d (w++[true])) (predict (E (d+1) w) (R d (w++[false])))

def late (P : ℕ) (E R : Profile T) : Fee := fun d j w =>
  distAt h2 (coarse P j) (R d (w++[false])) (E d (w++[false])) +
  distAt h2 (coarse P j) (R d (w++[true])) (E d (w++[true]))

theorem fine_child (P j : ℕ) : Coarsens (coarse (T:=T) P j) (fine P (j-1)) :=
  nest (by have h := monotone binsCfg (Nat.sub_le j 1); omega)

theorem coarse_energy (P : ℕ) {p : Weights (2^D) T} {ζ : ℝ}
    (a : ∀ z, 0 ≤ p z) (b : 0 ≤ ζ)
    {E R : Profile T} (e : NN E) (r : NN R) (j k : ℕ) :
    Y p ζ (coarse P) j k ≤
      64*forest (early P (readProfile p ζ) E R) j D k [] +
      64*forest (late P E R) j D k [] := by
  have z := reads_nn a b
  apply forest_linear
  intro d j w
  have key := grouped_coarse
    (z d (w++[false])) (z d (w++[true])) (e (d+1) w)
    (r d (w++[false])) (r d (w++[true])) (e d (w++[false])) (e d (w++[true]))
    (fine_child P j) (comparison binsCfg (width P) j)
  rw [distAt] at key
  simp only [pool_read] at key
  exact key

theorem coarse_bounded (P : ℕ) {p : Weights (2^D) T} {ζ : ℝ}
    (a : ∀ z, 0 ≤ p z) (b : 1/50 ≤ ζ)
    {E R : Profile T} (e : NN E) (r : NN R) (j k : ℕ) {B C : ℝ}
    (eq17fine : forest (early P (readProfile p ζ) E R) j D k [] ≤ B)
    (eq17coarse : forest (late P E R) j D k [] ≤ C) :
    Y p ζ (coarse P) j k / (2*ζ) ≤ 1600*(B+C) := by
  have u := coarse_energy P a (by linarith : 0 ≤ ζ) e r j k
  have pos : 0 ≤ Y p ζ (coarse P) j k := by
    let t := order (T:=T) D 1 (coarse P) j k (slow_nest _ _)
    have h := (information p ζ a (by linarith) t).2
    have i := Reveal.charge_nn a t.tree
    have l := (le_div_iff₀ (by linarith : 0 < 2*ζ)).mp (i.trans h)
    simpa using l
  have bc : 0 ≤ B+C := by linarith
  rw [div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right b bc]

#print axioms coarse_energy
#print axioms coarse_bounded

end
end FinalT2.Path.Slots

