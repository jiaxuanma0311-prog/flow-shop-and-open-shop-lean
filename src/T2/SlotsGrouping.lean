import T2.SlotsShift
import T2.SlotsHellinger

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

abbrev Vector (T : ℕ) := Clock T → ℝ
abbrev Profile (T : ℕ) := ℕ → Word → Vector T

def nn (x : Vector T) := ∀ i, 0 ≤ x i
def NN (E : Profile T) := ∀ d w, nn (E d w)

def pool (h : Bin T) (x : Vector T) (i : Clock T) := ∑ t ∈ block univ h i, x t
theorem pool_nn {x : Vector T} (h : Bin T) (a : nn x) : nn (pool h x) :=
  fun _ => sum_nonneg fun t _ => a t

theorem pool_comp (f g : Bin T) (x : Vector T) (z : Clock T) :
    pool (g ∘ f) x z = pool g (pool f x) z := by
  simp only [pool,block,sum_filter]
  simp_rw [Finset.ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (f i) (mem_univ _)]
  · simp
  · intro j _ ne
    simp [Ne.symm ne]

theorem pool_mix (h : Bin T) (x y : Vector T) (a b : ℝ) (z : Clock T) :
    pool h (fun i => a*x i+b*y i) z = a*pool h x z + b*pool h y z := by
  simp only [pool,sum_add_distrib,←mul_sum]

def distAt (f : ℝ → ℝ → ℝ) (h : Bin T) (x y : Vector T) :=
  ∑ i, f (pool h x i) (pool h y i)

theorem contraction (f : ℝ → ℝ → ℝ)
    (subadd : ∀ (S : Finset (Clock T)) (x y : Vector T), (∀ i ∈ S, 0 ≤ x i) →
      (∀ i ∈ S, 0 ≤ y i) → f (∑ i ∈ S, x i) (∑ i ∈ S, y i) ≤ ∑ i ∈ S, f (x i) (y i))
    {g h : Bin T} (c : Coarsens g h) {x y : Vector T} (a : nn x) (b : nn y) :
    distAt f g x y ≤ distAt f h x y := by
  obtain ⟨k,rfl⟩ := c
  unfold distAt
  simp only [pool_comp]
  apply (sum_le_sum (s:=univ) fun z _ => subadd (block univ k z) (pool h x) (pool h y)
    (fun i _ => pool_nn h a i) (fun i _ => pool_nn h b i)).trans
  simp only [block,sum_filter]
  rw [sum_comm]
  simp

theorem h2contract {g h : Bin T} (c : Coarsens g h) {x y : Vector T} (a : nn x) (b : nn y) :
    distAt h2 g x y ≤ distAt h2 h x y := contraction h2 h2group c a b
theorem chi_contract {g h : Bin T} (c : Coarsens g h) {x y : Vector T} (a : nn x) (b : nn y) :
    distAt χ g x y ≤ distAt χ h x y := contraction χ χ_group c a b

def readProfile (p : Weights (2^D) T) (ζ : ℝ) : Profile T :=
  fun d w => readAt p ζ d w id
theorem reads_nn {p : Weights (2^D) T} {ζ : ℝ} (a : ∀ i, 0 ≤ p i) (b : 0 ≤ ζ) :
    NN (readProfile p ζ) := fun d w => read_nn p ζ a b d w id

theorem pool_read (p : Weights (2^D) T) (ζ : ℝ) (h : Bin T)
    (d : ℕ) (w : Word) (z : Clock T) :
    pool h (readProfile p ζ d w) z = readAt p ζ d w h z := by
  simp only [pool,readProfile,readAt,grid,←mul_sum,Law.interchange]
  have atom (u : Word) (i : Clock T) :
      (∑ t ∈ block univ id i, p (index D u,t)) = p (index D u,i) := by
    simp [block,sum_filter]
  simp only [atom]

def sigma : ℝ := 1/2^24
def forecast (x y : ℝ) := (1-sigma)*x+sigma*y

theorem sigma_lo : 0 ≤ sigma := by norm_num [sigma]
theorem sigma_hi : sigma ≤ 1 := by norm_num [sigma]

theorem coarse_atom {x y e r : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ e) (d : 0 ≤ r)
    (s l m : ℝ) :
    χ x y ≤ 64*(h2 x r+h2 y s+h2 l e+h2 m (forecast e r)) +
      64*(h2 r l+h2 s m) := by
  have mix : h2 (forecast e r) (forecast e x) ≤ h2 x r := by
    have h := h2mix c c d a sigma_lo sigma_hi
    rw [show h2 e e = 0 by simp [h2],mul_zero,zero_add,h2symm r x] at h
    exact h.trans (mul_le_of_le_one_left (h2nn _ _) sigma_hi)
  have left : h2 (forecast e x) x ≤ h2 e x := by
    have h := h2mix c a a a sigma_lo sigma_hi
    rw [show h2 x x = 0 by simp [h2],mul_zero,add_zero,
      show (1-sigma)*x+sigma*x = x by ring] at h
    exact h.trans (mul_le_of_le_one_left (h2nn _ _) (sub_le_self _ sigma_lo))
  have one := h2step x (forecast e x) y
  rw [h2symm x (forecast e x),h2symm (forecast e x) y] at one
  have two := h2step x r e
  rw [h2symm x e] at two
  linarith only [(chi_h2 a b).2,one,two,h2step r l e,h2step y s (forecast e x),
    h2step s m (forecast e x),h2step m (forecast e r) (forecast e x),mix,left,
    h2nn x r,h2nn y s,h2nn l e,h2nn m (forecast e r),h2nn r l,h2nn s m]

#print axioms h2contract
#print axioms coarse_atom

end
end FinalT2.Path.Slots

