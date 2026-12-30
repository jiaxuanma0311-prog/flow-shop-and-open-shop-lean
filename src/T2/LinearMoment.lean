import T2.Linear

/- The choice and second moment calculation adapts GameProjection and
GameSound to explicit, nonsymmetric blocks. No fallback witness is used. -/
namespace FinalT2.Linear.Test
open FlowShop.Game
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {K X Y E I J B R S : Type} [Field K]
    (G : Test K X Y E I J B R S)

variable [Fintype E] [Nonempty E] [Fintype Y]

def project (y : Y) (r : J → K) := G.label y (r ∘ G.proj)
omit [Nonempty E] [Fintype Y] in
theorem inc_nn (y : Y) (e : E) : 0 ≤ G.game.inc y e :=
  div_nonneg (ind_nn _) (G.game.pos y).le
omit [Fintype Y] in
theorem prob_nn (y : Y) : 0 ≤ G.game.prob y :=
  div_nonneg (G.game.pos y).le (card_pos E).le

variable [Fintype I] [Fintype B] [Fintype K] (mu : X → Data I B K → ℝ)
def mass (y : Y) (a : E × (Data I B K)) := G.game.inc y a.1 * mu (G.left a.1) a.2

def good (y : Y) (a : E × (Data I B K)) :=
  G.mass mu y a * ind (G.Good (G.left a.1) a.2)

def readout (a : E × (Data I B K)) := G.row a.2 a.1 G.o

def popular (y : Y) (s : S) :=
  ∑ a, G.good mu y a * ind (s = G.project y (G.readout a))

variable (hn : ∀ x d, 0 ≤ mu x d) (hm : ∀ x, ∑ d, mu x d ≤ 1)

omit [Fintype I] [Fintype B] [Fintype K] in
include hn in
theorem mass_nn (y : Y) (a : E × (Data I B K)) : 0 ≤ G.mass mu y a :=
  mul_nonneg (G.inc_nn _ _) (hn _ _)

include hm in
theorem mass_le (y : Y) : ∑ a, G.mass mu y a ≤ 1 := by
  rw [Fintype.sum_prod_type,← G.game.inc_total y]
  apply Finset.sum_le_sum
  intro e _
  simp only [mass,←Finset.mul_sum]
  exact mul_le_of_le_one_right (G.inc_nn _ _) (hm _)

omit [Fintype I] [Fintype B] [Fintype K] in
include hn in
theorem good_nn (y : Y) (a : E × (Data I B K)) : 0 ≤ G.good mu y a :=
  mul_nonneg (G.mass_nn mu hn _ _) (ind_nn _)

include hn hm in
theorem good_le (y : Y) : ∑ a, G.good mu y a ≤ 1 := by
  refine le_trans ?_ (G.mass_le mu hm y)
  exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (G.mass_nn mu hn y a) (ind_le _)

include hn in
theorem popular_nn (y : Y) (s : S) : 0 ≤ G.popular mu y s :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (G.good_nn mu hn _ a) (ind_nn _))

variable [Fintype X]

include hn hm in
theorem popular_le {v : ℝ} (hv : G.game.RobustSound v) (s : Y → S) :
    ∑ y, G.game.prob y * G.popular mu y (s y) ≤ v := by
  let src' (a : Y × E) := G.left a.2
  let g (a : Y × E) (d : (Data I B K)) :=
    G.game.prob a.1 * (G.game.inc a.1 a.2 * (ind (G.Good (src' a) d) *
      ind (s a.1 = G.project a.1 (G.readout (a.2,d)))))
  have gn (a : Y × E) (d : (Data I B K)) : 0 ≤ g a d :=
    mul_nonneg (G.prob_nn _) (mul_nonneg (G.inc_nn _ _) (mul_nonneg (ind_nn _) (ind_nn _)))
  obtain ⟨sel,maximal⟩ := weighted_pure src' mu hn hm g gn

  let l (x : X) := tape (sel x)
  refine le_trans ?_ (hv l s)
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

  · let f (y : Y) (e : E) := ind (G.Good (G.left e) (sel (G.left e))) *
      ind (s y = G.project y (G.readout (e,sel (G.left e))))
    rw [Fintype.sum_prod_type]
    change (∑ y, ∑ e, G.game.prob y * (G.game.inc y e * f y e)) ≤ _
    simp_rw [← Finset.mul_sum]
    rw [G.game.uniform f]
    apply avg_mono
    intro e
    change f (G.right e) e ≤ ind (G.game.validHit e (l (G.left e)) (s (G.right e)))
    unfold f
    by_cases h : G.Good (G.left e) (sel (G.left e))
    · rw [show ind (G.Good (G.left e) (sel (G.left e))) = 1 by simp [ind,h],one_mul]
      apply ind_mono
      intro he
      refine ⟨h.2,?_⟩
      rw [he]
      apply congrArg (G.label (G.right e))
      exact funext fun q => (h.1.projection e rfl q).symm
    · rw [show ind (G.Good (G.left e) (sel (G.left e))) = 0 by simp [ind,h],zero_mul]
      exact ind_nn _
variable [Fintype J] [DecidableEq J]
def test (a : E × Data I B K) (u : Seed K J) := G.Accept a.1 u a.2

def accept (y : Y) (u : Seed K J) :=
  ∑ a, G.mass mu y a * ind (G.test a u)

def expensive (a : E × Data I B K) (u : Seed K J) :=
  ind (G.test a u ∧ ¬ G.Good (G.left a.1) a.2)

def high (y : Y) (u : Seed K J) :=
  ∑ a, G.mass mu y a * (cardR K * G.expensive a u)

def delta (y : Y) (u : Seed K J) := fluctuation (G.good mu y)
  (G.readout) (fun a => -rhs a.2 G.o) u

omit [Fintype E] [Nonempty E] [Fintype Y] [Fintype I] [Fintype B] [Fintype X] in
theorem expensive_avg (a : E × Data I B K) :
    avg (G.expensive a) ≤ 1 / cardR K ^ 2 := by
  by_cases h : G.Good (G.left a.1) a.2
  · have e (u) : G.expensive a u = 0 := by simp [expensive,h,ind]
    rw [funext e,avg_const]
    exact one_div_nonneg.mpr (sq_nonneg _)
  · have e (u) : G.expensive a u = ind (G.test a u) := by simp [expensive,h]
    rw [funext e]
    exact G.undecodable h



omit [DecidableEq J] [Fintype X] in
include hn hm in
theorem major (y : Y) (u : Seed K J) : cardR K * G.accept mu y u ≤
    G.high mu y u + 1 + G.delta mu y u := by
  refine le_trans ?_ (add_le_add (add_le_add (le_refl (G.high mu y u)) (G.good_le mu hn hm y)) le_rfl)
  unfold accept high delta fluctuation
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have w := G.mass_nn mu hn y a
  have q := card_pos K
  by_cases h : G.Good (G.left a.1) a.2
  · have e : ind (G.test a u) ≤ ind (lin (G.readout a) u = -rhs a.2 G.o) :=
      ind_mono (fun t => G.first t)
    have r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e w) q.le
    simp only [expensive,h,not_true_eq_false,and_false,good,err,
      show ind False = 0 by simp [ind],show ind True = 1 by simp [ind]]
    linarith
  · simp only [expensive,h,not_false_eq_true,and_true,good,
      show ind False = 0 by simp [ind]]
    exact le_of_eq (by ring)

variable {L : Type} [Fintype S] [Nonempty S] [Fintype L]

/- Lemma 4. A single right vertex and one vector of simultaneous tests.
   Every hypothesis on the labeling game is about deterministic labelings. -/
theorem simultaneous_tests
    (v : G.game.RobustSound (1 / cardR K ^ 2)) (size : Fintype.card L = Fintype.card K)
    (mu : L → X → Data I B K → ℝ)
    (hn : ∀ l x d, 0 ≤ mu l x d) (hm : ∀ l x, ∑ d, mu l x d ≤ 1) :
    ∃ y u, ∀ l, G.accept (mu l) y u ≤ 3 / cardR K := by
  let best (l : L) (y : Y) := (choose_favorite (G.popular (mu l) y)).choose
  let M (l : L) (y : Y) := G.popular (mu l) y (best l y)
  apply simultaneous (cardR K) (card_pos K) (by unfold cardR; rw [size])
    G.game.prob G.prob_nn G.game.prob_total
    (fun l => G.accept (mu l))
    (fun l => G.high (mu l))
    (fun l => G.delta (mu l)) M
  · intro l
    exact G.major (mu l) (hn l) (hm l)
  · intro l y u
    exact Finset.sum_nonneg fun a _ => mul_nonneg (G.mass_nn _ (hn l) y a)
      (mul_nonneg (card_pos K).le (ind_nn _))
  · intro l y
    exact sum_avg_cost (G.mass (mu l) y) (G.mass_nn _ (hn l) y)
      (G.mass_le _ (hm l) y) (G.expensive) (G.expensive_avg)
  · intro l y
    exact variance (G.good (mu l) y) (G.good_nn _ (hn l) y)
      (G.good_le _ (hn l) (hm l) y) (G.readout) (fun a => -rhs a.2 G.o)
      (fun a => G.project y (G.readout a))
      (fun _ _ eq => congrArg (G.project y) eq) (M l y)
      (G.popular_nn _ (hn l) y (best l y))
      (choose_favorite (G.popular (mu l) y)).choose_spec
  · intro l
    exact G.popular_le _ (hn l) (hm l) v (best l)

#print axioms simultaneous_tests

end
end FinalT2.Linear.Test
