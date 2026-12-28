import GameChoice
import GameTest

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {K X Y E I J S D : Type} [Field K] [Fintype Y] [Fintype E]

/- Conditional incoming-edge distributions. Parallel edges are distinct
   indices, and unused indices can be assigned probability zero. -/
structure Model (K X Y E I J S : Type) [Field K] [Fintype Y] [Fintype E] where
  p : Y → ℝ
  p_nn : ∀ y, 0 ≤ p y
  p_sum : ∑ y, p y = 1
  w : Y → E → ℝ
  w_nn : ∀ y e, 0 ≤ w y e
  w_sum : ∀ y, ∑ e, w y e = 1
  src : Y → E → X
  C : X → Circuit I
  o : I
  idx : Y → E → J → I
  exposes : ∀ y e i, (C (src y e)).bit i → ∃ j, idx y e j = i
  project : Y → (J → K) → S
  fallback : X → I → K
  valid : ∀ x, Valid (C x) o (fallback x)

namespace Model
variable (G : Model K X Y E I J S)

def score (l : X → I → K) (s : Y → S) : ℝ :=
  ∑ y, G.p y * ∑ e, G.w y e * ind (s y = G.project y (l (G.src y e) ∘ G.idx y e))

def ValueLE (v : ℝ) := ∀ l s, (∀ x, Valid (G.C x) G.o (l x)) → G.score l s ≤ v

variable [Fintype D] (data : D → Vector K I) (mu : X → D → ℝ)

def low (x : X) (d : D) := (data d).Low (G.C x) G.o

def mass (y : Y) (a : E × D) := G.w y a.1 * mu (G.src y a.1) a.2

def good (y : Y) (a : E × D) :=
  G.mass mu y a * ind (G.low data (G.src y a.1) a.2)

def readout (y : Y) (a : E × D) := (data a.2).row (G.idx y a.1) G.o

def popular (y : Y) (s : S) :=
  ∑ a, G.good data mu y a * ind (s = G.project y (G.readout data y a))

variable (hn : ∀ x d, 0 ≤ mu x d) (hm : ∀ x, ∑ d, mu x d ≤ 1)

omit [Fintype D] in
include hn in
theorem mass_nn (y : Y) (a : E × D) : 0 ≤ G.mass mu y a :=
  mul_nonneg (G.w_nn _ _) (hn _ _)

include hm in
theorem mass_le (y : Y) : ∑ a, G.mass mu y a ≤ 1 := by
  rw [Fintype.sum_prod_type,← G.w_sum y]
  apply Finset.sum_le_sum
  intro e _
  simp only [mass,←Finset.mul_sum]
  exact mul_le_of_le_one_right (G.w_nn _ _) (hm _)

omit [Fintype D] in
include hn in
theorem good_nn (y : Y) (a : E × D) : 0 ≤ G.good data mu y a :=
  mul_nonneg (G.mass_nn mu hn _ _) (ind_nn _)

include hn hm in
theorem good_le (y : Y) : ∑ a, G.good data mu y a ≤ 1 := by
  refine le_trans ?_ (G.mass_le mu hm y)
  exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (G.mass_nn mu hn y a) (ind_le _)

include hn in
theorem popular_nn (y : Y) (s : S) : 0 ≤ G.popular data mu y s :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (G.good_nn data mu hn _ a) (ind_nn _))

variable [Fintype X] [Nonempty D]

include hn hm in
theorem popular_le {v : ℝ} (hv : G.ValueLE v) (s : Y → S) :
    ∑ y, G.p y * G.popular data mu y (s y) ≤ v := by
  let src' (a : Y × E) := G.src a.1 a.2
  let g (a : Y × E) (d : D) :=
    G.p a.1 * (G.w a.1 a.2 * (ind (G.low data (src' a) d) *
      ind (s a.1 = G.project a.1 (G.readout data a.1 (a.2,d)))))
  have gn (a : Y × E) (d : D) : 0 ≤ g a d :=
    mul_nonneg (G.p_nn _) (mul_nonneg (G.w_nn _ _) (mul_nonneg (ind_nn _) (ind_nn _)))
  obtain ⟨sel,maximal⟩ := weighted_pure src' mu hn hm g gn
  let l (x : X) : I → K :=
    if G.low data x (sel x) then (data (sel x)).H G.o else G.fallback x
  have legal (x) : Valid (G.C x) G.o (l x) := by
    unfold l
    split
    · rename_i h
      exact (data _).decode _ _ h
    · exact G.valid _
  refine le_trans ?_ (hv l s legal)
  refine le_trans ?_ (le_trans maximal ?_)
  · rw [Fintype.sum_prod_type (fun a => ∑ d, mu (src' a) d * g a d)]
    unfold popular
    simp_rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro d _
    simp only [mass,good,g,src']
    exact le_of_eq (by ring)
  · rw [Fintype.sum_prod_type]
    unfold score
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    apply Finset.sum_le_sum
    intro e _
    refine mul_le_mul_of_nonneg_left ?_ (G.p_nn y)
    refine mul_le_mul_of_nonneg_left ?_ (G.w_nn y e)
    by_cases h : G.low data (G.src y e) (sel (G.src y e))
    · simp [l,src',h,ind,readout,Vector.row,Function.comp_def]
      exact le_rfl
    · unfold src'
      rw [show ind (G.low data (G.src y e) (sel (G.src y e))) = 0 by simp [ind,h],zero_mul]
      exact ind_nn _

end Model

end
end FlowShop.Game
