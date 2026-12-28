import GameProjection
import GameMoments

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {K X Y E I J S D L : Type} [Field K] [Fintype K] [Fintype Y] [Fintype E]
  [Fintype J] [DecidableEq J] [Fintype D]

namespace Model
variable (G : Model K X Y E I J S) (data : D → Vector K I) (mu : X → D → ℝ)

def test (y : Y) (a : E × D) (u : Seed K J) :=
  (data a.2).Test (G.C (G.src y a.1)) G.o (G.idx y a.1) u

def accept (y : Y) (u : Seed K J) :=
  ∑ a, G.mass mu y a * ind (G.test data y a u)

def expensive (y : Y) (a : E × D) (u : Seed K J) :=
  ind (G.test data y a u ∧ ¬ G.low data (G.src y a.1) a.2)

def high (y : Y) (u : Seed K J) :=
  ∑ a, G.mass mu y a * (cardR K * G.expensive data y a u)

def delta (y : Y) (u : Seed K J) := fluctuation (G.good data mu y)
  (G.readout data y) (fun a => -(data a.2).b G.o) u

omit [Fintype D] in
theorem expensive_avg (y : Y) (a : E × D) :
    avg (G.expensive data y a) ≤ 1 / cardR K ^ 2 := by
  by_cases h : G.low data (G.src y a.1) a.2
  · have e (u) : G.expensive data y a u = 0 := by simp [expensive,h,ind]
    rw [funext e,avg_const]
    exact one_div_nonneg.mpr (sq_nonneg _)
  · have e (u) : G.expensive data y a u = ind (G.test data y a u) := by simp [expensive,h]
    rw [funext e]
    exact (data a.2).high_bound _ _ _ (G.exposes y a.1) h

variable (hn : ∀ x d, 0 ≤ mu x d) (hm : ∀ x, ∑ d, mu x d ≤ 1)

omit [DecidableEq J] in
include hn hm in
theorem major (y : Y) (u : Seed K J) : cardR K * G.accept data mu y u ≤
    G.high data mu y u + 1 + G.delta data mu y u := by
  refine le_trans ?_ (add_le_add (add_le_add (le_refl (G.high data mu y u)) (G.good_le data mu hn hm y)) le_rfl)
  unfold accept high delta fluctuation
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have w := G.mass_nn mu hn y a
  have q := card_pos K
  by_cases h : G.low data (G.src y a.1) a.2
  · have e : ind (G.test data y a u) ≤ ind (lin (G.readout data y a) u = -(data a.2).b G.o) :=
      ind_mono (fun t => (data a.2).lead_test _ _ _ t)
    have r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e w) q.le
    simp only [expensive,h,not_true_eq_false,and_false,good,err,
      show ind False = 0 by simp [ind],show ind True = 1 by simp [ind]]
    linarith
  · simp only [expensive,h,not_false_eq_true,and_true,good,
      show ind False = 0 by simp [ind]]
    exact le_of_eq (by ring)

end Model

variable [Nonempty D] [Fintype X] [Fintype S] [Nonempty S] [Fintype L]

/- Lemma 4. A single right vertex and one vector of simultaneous tests.
   Every hypothesis on the labeling game is about deterministic labelings. -/
theorem lemma4 (G : Model K X Y E I J S) (data : D → Vector K I)
    (v : G.ValueLE (1 / cardR K ^ 2)) (size : Fintype.card L = Fintype.card K)
    (mu : L → X → D → ℝ)
    (hn : ∀ l x d, 0 ≤ mu l x d) (hm : ∀ l x, ∑ d, mu l x d ≤ 1) :
    ∃ y u, ∀ l, G.accept data (mu l) y u ≤ 3 / cardR K := by
  let best (l : L) (y : Y) := (choose_favorite (G.popular data (mu l) y)).choose
  let M (l : L) (y : Y) := G.popular data (mu l) y (best l y)
  apply simultaneous (cardR K) (card_pos K) (by unfold cardR; rw [size])
    G.p G.p_nn G.p_sum
    (fun l => G.accept data (mu l))
    (fun l => G.high data (mu l))
    (fun l => G.delta data (mu l)) M
  · intro l
    exact G.major data (mu l) (hn l) (hm l)
  · intro l y u
    exact Finset.sum_nonneg fun a _ => mul_nonneg (G.mass_nn _ (hn l) y a)
      (mul_nonneg (card_pos K).le (ind_nn _))
  · intro l y
    exact sum_avg_cost (G.mass (mu l) y) (G.mass_nn _ (hn l) y)
      (G.mass_le _ (hm l) y) (G.expensive data y) (G.expensive_avg data y)
  · intro l y
    exact variance (G.good data (mu l) y) (G.good_nn data _ (hn l) y)
      (G.good_le data _ (hn l) (hm l) y) (G.readout data y) (fun a => -(data a.2).b G.o)
      (fun a => G.project y (G.readout data y a))
      (fun _ _ eq => congrArg (G.project y) eq) (M l y)
      (G.popular_nn data _ (hn l) y (best l y))
      (choose_favorite (G.popular data (mu l) y)).choose_spec
  · intro l
    exact G.popular_le data _ (hn l) (hm l) v (best l)

#print axioms lemma4

end
end FlowShop.Game
