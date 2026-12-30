import T2.SlotsGrouping
import Contraction

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Endpoints
def bSmall : ℝ := 1/256
def alpha : ℝ := 1-bSmall

theorem gap {u x y : ℝ} (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y) :
    (χ u x + χ u y)/2 ≤ χ u ((x+y)/2) + χ x y := by
  rcases a.eq_or_lt with r|r
  · have eq (z : ℝ) : χ 0 z = z := by
      by_cases h : z = 0
      · simp [χ,h]
      unfold χ
      field_simp
      ring
    rw [←r,eq,eq,eq]
    linarith [χ_nn b c]
  rcases (add_nonneg b c).eq_or_lt with h|h
  · have xx : x = 0 := by linarith
    have yy : y = 0 := by linarith
    simp [xx,yy,χ]
  have px : 0 < u+x := by positivity
  have py : 0 < u+y := by positivity
  have pz : 0 < u+(x+y)/2 := by positivity
  have eq : (χ u x + χ u y)/2 - χ u ((x+y)/2) =
      u^2*(x-y)^2/((u+x)*(u+y)*(u+(x+y)/2)) := by
    unfold χ
    field_simp
    ring
  rw [←sub_le_iff_le_add',eq,χ,div_le_div_iff₀ (by positivity) h]
  have p : u*(x+y) ≤ (u+x)*(u+y) := by nlinarith
  have q := mul_le_mul p (by linarith : u ≤ u+(x+y)/2) a (mul_nonneg px.le py.le)
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg (x-y))]

theorem ideal_contract {u x y : ℝ} (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y) :
    (χ u x + χ (forecast u x) y)/2 ≤
      (1-sigma/8)*χ u ((x+y)/2) + (1+5*sigma/8)*χ x y := by
  have m := χ_mix a b c sigma_lo sigma_hi
  have g := gap a b c
  have n := mul_le_mul_of_nonneg_left (χ_neighbor a b c) sigma_lo
  unfold forecast
  linarith only [g,n,m]

theorem mass_error {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    |x-y| ≤ h2 x y + 2*√y*|√x-√y| := by
  rw [show x-y = (√x-√y)^2 + 2*√y*(√x-√y) by linarith [sq_sqrt a,sq_sqrt b]]
  exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*√y)]; rfl)

theorem chi_restore {x y z : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z) :
    χ x z ≤ (1+sigma/16)*χ y z + 2^34*h2 x y := by
  obtain ⟨t,h,e⟩ := χ_opt a c
  have err : (2*t-t^2)*(x-y) ≤ 3*|t| *h2 x y + 6*|t| *√y*|√x-√y| := by
    have u : |2*t-t^2| ≤ 3*|t| := by
      rw [show 2*t-t^2=t*(2-t) by ring,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by norm_num;linarith))
        (abs_nonneg _)
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul u (mass_error a b) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have young : 6*|t| *√y*|√x-√y| ≤ (1/2^29)*t^2*y + (9*2^29)*h2 x y := by
    have eq : (|t| *√y)^2=t^2*y := by rw [mul_pow,sq_abs,sq_sqrt b]
    have eq' : |√x-√y|^2 = h2 x y := sq_abs _
    linarith only [sq_nonneg (|t| *√y-(3*2^29)*|√x-√y|),eq,eq']
  have d : 0 < 1+sigma/16 := by norm_num [sigma]
  have dual := mul_le_mul_of_nonneg_left (χ_sup b c (t/(1+sigma/16))) d.le
  have n := mul_le_mul_of_nonneg_right h (h2nn x y)
  rw [e]
  unfold FlowShop.CurrentPaths.test at dual ⊢
  norm_num [sigma] at dual ⊢
  linarith only [err,young,n,dual,h2nn x y,
    mul_nonneg (sq_nonneg t) b,mul_nonneg (sq_nonneg t) c]

theorem restored_contract {u x y l r : ℝ}
    (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y) (d : 0 ≤ l) (e : 0 ≤ r) :
    (χ l x + χ r y)/2 ≤
      (1-sigma/16)*χ u ((x+y)/2) + 2*χ x y + 2^33*(h2 l u+h2 r (forecast u x)) := by
  have mix : 0 ≤ forecast u x := add_nonneg
    (mul_nonneg (sub_nonneg.mpr sigma_hi) a) (mul_nonneg sigma_lo b)
  have L := chi_restore d a b
  have R := chi_restore e mix c
  have G := ideal_contract a b c
  norm_num [sigma] at L R G ⊢
  linarith only [L,R,G,χ_nn b c,χ_nn a (show 0 ≤ (x+y)/2 by positivity)]

theorem mix_cost {u x y : ℝ} (a : 0 ≤ u) (b : 0 ≤ x) (c : 0 ≤ y) :
    let l := x + alpha*(1+sigma)*(u-x)
    let r := y + alpha*(forecast u x-y)
    χ l r ≤ 2*bSmall*χ x y + (4*sigma^2/bSmall)*χ u ((x+y)/2) := by
  intro l r
  have lo : 0 ≤ l := by unfold l; norm_num [alpha,bSmall,sigma];linarith
  have ro : 0 ≤ r := by unfold r; norm_num [alpha,bSmall,sigma,forecast];linarith
  obtain ⟨t,_,eq⟩ := χ_opt lo ro
  have D : l-r = (bSmall-alpha*sigma)*(x-y)+2*alpha*sigma*(u-(x+y)/2) := by
    unfold l r forecast alpha
    ring
  have U : l+r = 2*(alpha*u+bSmall*((x+y)/2)) := by unfold l r forecast alpha;ring
  have X := dual_scaled b c (by norm_num [bSmall] : 0 < bSmall/2) t (bSmall-alpha*sigma)
  have Y := dual_scaled a (by positivity : 0 ≤ (x+y)/2)
    (by norm_num [bSmall] : 0 < bSmall) t (2*alpha*sigma)
  rw [eq,FlowShop.CurrentPaths.test,D,U]
  norm_num [sigma,alpha,bSmall] at X Y ⊢
  linarith only [X,Y,χ_nn b c,χ_nn a (show 0 ≤ (x+y)/2 by positivity),
    mul_nonneg (sq_nonneg t) a]

#print axioms restored_contract
#print axioms mix_cost

end
end FinalT2.Path.Slots

