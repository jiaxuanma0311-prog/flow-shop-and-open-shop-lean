import ResetKernel
import Mathlib.Tactic.LinearCombination
/-! The asymmetric binary tree in Appendix A.1. Probabilities use exact
real arithmetic. An untruncated count n+1 has index n, starting at zero. -/
namespace FlowShop.CurrentPaths
noncomputable section
open Real Finset
variable {Ω : Type}

/-- Visit masses at an arbitrary prefix below a fixed root. Bit false
means left, true means right. -/
def visit (β : ℝ) : List Bool → ℝ
  | [] => 1
  | false :: l => (1/2+β) * visit β l
  | true :: l => (1/2) * visit β l

def budget (ρ S : ℝ) : List Bool → ℝ
  | [] => S
  | false :: l => ρ * budget ρ S l
  | true :: l => budget ρ S l

theorem balance {β ρ S : ℝ} (rel : (1+2*β)*ρ = 1) (bits : List Bool) :
    visit β bits * budget ρ S bits = S * (1/2:ℝ)^bits.length := by
  induction bits with
  | nil => simp [budget,visit]
  | cons b l ih =>
    cases b <;> rw [visit,budget,List.length_cons,pow_succ,← mul_assoc S,← ih]
    · linear_combination (visit β l * budget ρ S l / 2)*rel
    · ring

/-- The probability of visiting the right child after visiting the left
is beta, whereas the marginal probability of a right visit is 1/2.
The second equation gives the pre-correction exit law. -/
theorem entry_exit (β E L R : ℝ) :
    (1/2-β)*E + β*L = ((1-2*β)*E + 2*β*L)/2 ∧
    (1/2)*L + (1/2-β)*R + β*R = (L+R)/2 := by
  constructor <;> ring

def geomAtom (p : ℝ) (n : ℕ) := p * (1-p)^n

/-- Convolution for the 'both' branch. -/
def together (x y : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range n, x k * y (n-1-k)

theorem together_step (p : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    together (geomAtom p) y (n+1) =
      p*y n + (1-p)*together (geomAtom p) y n := by
  unfold together
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [geomAtom, Nat.add_sub_cancel, Nat.sub_zero,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show n - (i+1) = n-1-i by omega,pow_succ]
  ring

/-- The local probability recurrence determines all parent atom weights,
without deriving a distribution from a formal power-series identity. -/
theorem law_step {p β ρ : ℝ} (rel : (1+2*β)*ρ = 1)
    (y : ℕ → ℝ)
    (split : ∀ n, y n = (1/2)*geomAtom p n + (1/2-β)*y n +
      β*together (geomAtom p) y n) :
    ∀ n, y n = geomAtom (ρ*p) n := by
  have scr : ∀ n, y n = ρ * geomAtom p n + (1-ρ)*together (geomAtom p) y n := by
    intro n
    linear_combination 2*ρ * (split n) +
      (together (geomAtom p) y n - y n) * rel
  intro n
  induction n with
  | zero => simpa [geomAtom,together] using scr 0
  | succ n ih =>
    have diff := scr (n+1)
    rw [together_step,show geomAtom p (n+1) = (1-p)*geomAtom p n by
      unfold geomAtom; rw [pow_succ]; ring] at diff
    have step : y (n+1) = (1-ρ*p)*y n := by
      linear_combination diff - (1-p)*(scr n)
    rw [step,ih]
    unfold geomAtom
    rw [pow_succ]
    ring

theorem binary_count {β ρ : ℝ} (rel : (1+2*β)*ρ = 1) (y : ℕ → ℕ → ℝ)
    (base : ∀ n, y 0 n = if n = 0 then 1 else 0)
    (split : ∀ j n, y (j+1) n = (1/2)*y j n + (1/2-β)*y (j+1) n +
      β*together (y j) (y (j+1)) n) (j : ℕ) :
    y j = geomAtom (ρ^j) := by
  induction j with
  | zero =>
    funext n
    cases n <;> simp [base,geomAtom]
  | succ j ih =>
    rw [pow_succ',funext (law_step (p:=ρ^j) rel (y (j+1)) (by
      rw [← ih]
      exact split j))]

theorem small_count {p S : ℝ} (pos : 0 < p) (le : p ≤ 1) (cancel : p*S = 1)
    {n : ℕ} (hn : (n:ℝ) ≤ S / 4) :
    ∑ k ∈ range n, geomAtom p k ≤ 1/4 := by
  calc
    _ ≤ ∑ _k ∈ range n, p :=
      Finset.sum_le_sum fun k _ => mul_le_of_le_one_right pos.le
        (pow_le_one₀ (by linarith) (by linarith))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left hn pos.le]

open FlowShop.ResetKernel

/-- This is the exact randomized trimming kernel, including ties and
the terminal atom corresponding to infinity. The input need not be uniform. -/
theorem marked_tail {T : ℕ} (w : Ω → ℝ) (y : Ω → Fin (T+2))
    {t : Fin (T+2)} {η : ℝ} (nn : ∀ x, 0 ≤ w x) (one : HasSum w 1)
    (lo : 0 ≤ η) (hi : η ≤ 1) (h : ∀ x, t ≤ y x) {u : ℕ} (ut : t.val < u) :
    1 - cdf (weight w y η) (output t y) u =
      max 0 (1 - cdf w y u - η) := by
  rw [cdf_output nn one lo hi h u,if_pos ut]
  rcases le_total 1 (cdf w y u+η) with e|e
  · rw [min_eq_left e,max_eq_left (by linarith)]
    ring
  · rw [min_eq_right e,max_eq_right (by linarith)]
    ring

open FlowShop.CallFlows

/-- Each branch's list of independent calls can be of a different length.
Only the uncorrected generated calls need to be monotone. -/
theorem local_dominance {T : ℕ} (w : Ω → ℝ) (y : Ω → Fin (T+2))
    {t : Fin (T+2)} {η : ℝ} (nn : ∀ x, 0 ≤ w x) (one : HasSum w 1)
    (lo : 0 ≤ η) (hi : η ≤ 1) (h : ∀ x, t ≤ y x) {u : ℕ} (ut : t.val < u)
    {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ a, 0 ≤ p a)
    (visits : X → List Visit) (reward : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ reward i) (hdec : Antitone reward)
    (ref : cdf w y u =
      ∑ a, p a * through Visit.full (T+2) reward (visits a) t.val)
    {success : ℝ} (upper : success ≤ 1)
    (localTest : success ≤
      (∑ a, p a * through Visit.short (T+2) reward (visits a) t.val) + η) :
    success ≤ cdf (weight w y η) (output t y) u := by
  rw [cdf_output nn one lo hi h u,if_pos ut,ref]
  exact le_min upper (localTest.trans (add_le_add_right
    (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      ((ordered_visits (visits a) (T+2) reward hr hdec).2.2 t.val) (hp a)) _))

/-- Readability of a string requires a strictly increasing sequence of
available slots. A padded sorted supersequence cannot repair failure. -/
def readable {X : Type} (table : X → ℕ → Prop) : List X → ℕ → Prop
  | [], _ => True
  | x::xs, t => ∃ u, t < u ∧ table x u ∧ readable table xs u

theorem drop_reads {X : Type} {table : X → ℕ → Prop} {xs ys : List X}
    (sub : xs.Sublist ys) {a b : ℕ} (ab : a ≤ b) (good : readable table ys b) :
    readable table xs a := by
  induction sub generalizing a b with
  | slnil => exact trivial
  | cons x _ ih =>
    obtain ⟨u,bu,_,rest⟩ := good
    exact ih (ab.trans bu.le) rest
  | cons₂ x _ ih =>
    obtain ⟨u,bu,pair,rest⟩ := good
    exact ⟨u,lt_of_le_of_lt ab bu,pair,ih le_rfl rest⟩

variable {K : Type}

/-- Conditional success probabilities indexed by the uniformly chosen k. -/
theorem half_good [Fintype K] (a : K → ℝ)
    (hi : ∀ k, a k ≤ 1) (pass : 7/8 * (Fintype.card K : ℝ) ≤ ∑ k, a k) :
    (Fintype.card K : ℝ)/2 ≤ ∑ k, if 3/4 ≤ a k then (1:ℝ) else 0 := by
  have point (k : K) : 4*a k ≤ 3 + (if 3/4 ≤ a k then (1:ℝ) else 0) := by
    split <;> linarith [hi k]
  have h := Finset.sum_le_sum (s:=univ) (fun k _ => point k)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  linarith

/-- Markov and sublist monotonicity on the same finite seed space.
For the paper ε is the relative excess in the length upper bound. -/
theorem undo_adjustment {X : Type} [Fintype Ω] (w : Ω → ℝ)
    (nn : ∀ i, 0 ≤ w i) (table : X → ℕ → Prop)
    (raw padded : Ω → List X) {s : ℕ} (positive : 0 < s)
    (pad : ∀ i, (raw i).length ≤ s → (raw i).Sublist (padded i))
    (ok₁ : ∀ i, Decidable (readable table (padded i) 1))
    (ok₂ : ∀ i, Decidable (readable table (raw i) 1))
    {ε : ℝ}
    (success : 3/4 ≤ ∑ i, @ite ℝ (readable table (padded i) 1) (ok₁ i) (w i) 0)
    (small : ∑ i, w i * ((raw i).length:ℝ) ≤ s * (1/4 + ε)) :
    1/2 - ε ≤ ∑ i, @ite ℝ (readable table (raw i) 1) (ok₂ i) (w i) 0 := by
  have sp : 0 < (s:ℝ) := by exact_mod_cast positive
  let p := fun i => @ite ℝ (readable table (padded i) 1) (ok₁ i) (w i) 0
  let q := fun i => @ite ℝ (readable table (raw i) 1) (ok₂ i) (w i) 0
  have point (i) : (s:ℝ)*(p i - q i) ≤ w i * ((raw i).length:ℝ) := by
    have plus : 0 ≤ w i * ((raw i).length:ℝ) := mul_nonneg (nn i) (Nat.cast_nonneg _)
    by_cases h : (raw i).length ≤ s
    · have pq : p i ≤ q i := by
        unfold p q
        split
        · next r => rw [if_pos (drop_reads (pad i h) le_rfl r)]
        · split <;> simp [nn]
      exact (mul_nonpos_of_nonneg_of_nonpos sp.le (sub_nonpos.mpr pq)).trans plus
    · have pq : p i - q i ≤ w i := by
        unfold p q
        split <;> split <;> linarith [nn i]
      have s' : (s:ℝ) ≤ (raw i).length := by exact_mod_cast le_of_not_ge h
      exact (mul_le_mul_of_nonneg_left pq sp.le).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left s' (nn i))
  have all := (Finset.sum_le_sum (s:=univ) (fun i _ => point i)).trans small
  rw [← mul_sum,sum_sub_distrib] at all
  have b := le_of_mul_le_mul_left all sp
  change 3/4 ≤ ∑ i, p i at success
  change 1/2 - ε ≤ ∑ i, q i
  linarith

/-- Lower bound on the uncancelled mass for a single good k. All
indicators and counts occur in a common law. Cancellations can depend
on both the number of leaves and the exit clock. -/
theorem surviving (w count lost finite : Ω → ℝ) (short done : Ω → Prop)
    [DecidablePred short] [DecidablePred done]
    {S ε loss probShort probDone mass : ℝ} (sp : 0 < S)
    (nn : ∀ i, 0 ≤ w i) (nf : ∀ i, 0 ≤ finite i) (nl : ∀ i, 0 ≤ lost i)
    (large : ∀ i, ¬short i → S/4 ≤ count i)
    (keep : ∀ i, done i → count i - lost i ≤ finite i)
    (p₁ : HasSum (fun i => if done i then w i else 0) probDone)
    (p₂ : HasSum (fun i => if short i then w i else 0) probShort)
    (p₃ : HasSum (fun i => w i * lost i) loss)
    (p₄ : HasSum (fun i => w i * finite i) (S * mass))
    (good : 1/2-ε ≤ probDone) (shortBound : probShort ≤ 1/4)
    (lossBound : loss + S*ε/4 ≤ S/80) :
    1/20 ≤ mass := by
  have key : (S/4)*(probDone - probShort) ≤ S*mass + loss := by
    refine hasSum_le ?_ ((p₁.sub p₂).mul_left (S/4)) (p₄.add p₃)
    intro i
    dsimp only
    have n := nn i
    have z := add_nonneg (mul_nonneg n (nf i)) (mul_nonneg n (nl i))
    by_cases d : done i
    · rw [if_pos d]
      by_cases q : short i
      · rwa [if_pos q,sub_self,mul_zero]
      rw [if_neg q,sub_zero,mul_comm,← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [large i q,keep i d]) n
    · rw [if_neg d]
      split
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans z
      · rwa [sub_self,mul_zero]
  apply le_of_mul_le_mul_left _ sp
  linarith [mul_le_mul_of_nonneg_left (sub_le_sub good shortBound) sp.le]
