import T2.SchedPass
import RealTimes

namespace SharpFlow.Choices
open FlowShop FlowShop.Game Window
open scoped Classical
noncomputable section

variable {n P : ℕ} (a : Choices n P) (all : a.fullSpectrum)
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
  (path : ∀ e, Ω → Fin (lengthAt P e) → ℕ)

/-- A whole subline must fit. This allows a seed to be witnessed by any
job with exactly the same path. Requiring identity of seeds only reduces
the passing fraction. -/
def passesReal (r : ℕ → ℕ → ℝ) (l : ℕ) (b Γ : ℝ) (e : ℕ) (w : Ω) :=
  ∃ j i k, j < n ∧ i < P ∧ k < P ∧ a.line ⟨j,i,k,0⟩ = l ∧
    a.exp j i k = e ∧ (∀ t : Fin (lengthAt P e), a.path j i k (Fin.val t) = path e w t) ∧
    ∀ m, m < a.count → a.line (a.record m) = l →
      b ≤ r m j ∧ r m j + (a.routes all).matrix m j ≤ b + Γ

private theorem translate_clock {A : Grid} {m : ℕ} {r : ℕ → ℕ → ℝ} {C : ℝ}
    (run : RealTimes.Rectangular A r m n C) (b : ℝ) :
    RealTimes.Rectangular A (fun i j => r i j + (⌈b⌉₊ - b)) m n (C + (⌈b⌉₊ - b)) := by
  refine ⟨fun i j hi hj => add_nonneg (run.nonneg i j hi hj)
    (sub_nonneg.mpr (Nat.le_ceil b)),?_,?_,?_⟩
  · intro i j hi hj
    rw [add_right_comm]
    exact add_le_add_right (run.cap i j hi hj) _
  · intro i k j hik hk hj
    rw [add_right_comm]
    exact add_le_add_right (run.route i k j hik hk hj) _
  · intro i j k hi hj hk hp hq
    rw [add_right_comm,add_right_comm (r i k)]
    exact (run.mutex i j k hi hj hk hp hq).imp (fun h => add_le_add_right h _)
      (fun h => add_le_add_right h _)

private theorem move_interval {b x : ℝ} {D L q : ℕ} (hd : 0 < D)
    (lo : b ≤ x) (hi : x + q ≤ b + (L:ℝ)/D) :
    D*⌈b⌉₊ ≤ D*⌊x + (⌈b⌉₊ - b)⌋₊ ∧
    D * (⌊x + (⌈b⌉₊ - b)⌋₊ + q) ≤ D*⌈b⌉₊ + L := by
  have hl : (⌈b⌉₊:ℝ) ≤ x + (⌈b⌉₊ - b) := by linarith
  refine ⟨Nat.mul_le_mul_left _ (Nat.le_floor hl),?_⟩
  have fl := Nat.floor_le ((Nat.cast_nonneg _).trans hl)
  have h : (⌊x + (⌈b⌉₊ - b)⌋₊:ℝ) + q - (⌈b⌉₊:ℝ) ≤ (L:ℝ)/D := by linarith
  have z := (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < D)).mp h
  have out : (D:ℝ) * ((⌊x + (⌈b⌉₊ - b)⌋₊:ℝ) + q) ≤ D*(⌈b⌉₊:ℝ) + L := by linarith
  exact_mod_cast out

/-- Frozen Lemma 5, for arbitrary real starts and window origin,
including completion exactly at the right endpoint. -/
theorem lemma5_real [Fact P.Prime] {r : ℕ → ℕ → ℝ} {C : ℝ} {p d : ℕ}
    (run : RealTimes.Rectangular (a.routes all).matrix r a.count n C)
    (hj : 0 < a.J) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < P → PathBound (path e) p d a.J P)
    (inc : ∀ e, e < P → ∀ w, StrictMono (path e w)) (l : ℕ) (b : ℝ) :
    let Γ := ((p*P*volume a.count n P : ℕ):ℝ)/((48*d : ℕ):ℝ)
    avg (fun x : ZMod P => avg (fun w => ind (a.passesReal all path r l b Γ (-x).val w))) ≤ 8/9 := by
  intro Γ
  refine le_trans ?_ (a.lemma5_integral all path
    (RealTimes.integral (translate_clock run b)) hj hp ratio bound inc l (48*d*⌈b⌉₊))
  apply avg_mono
  intro x
  apply avg_mono
  intro w
  by_cases e : a.passesReal all path r l b Γ (-x).val w
  · rw [show ind _ = 1 from if_pos e]
    refine le_of_eq (Eq.symm (if_pos ?_))
    obtain ⟨j,i,k,hj',hi,hk,line,exp,pa,within⟩ := e
    refine ⟨j,i,k,hj',hi,hk,line,exp,pa,?_⟩
    intro t ht
    obtain ⟨lt,eq⟩ := a.atMachine_ok hj' hi hk ht
    have loc : a.line (a.record (a.atMachine j i k t)) = l := by rw [eq]; exact line
    obtain ⟨lo,up⟩ := within _ lt loc
    exact move_interval (by omega : 0 < 48*d) lo up
  · rw [show ind _ = 0 from if_neg e]
    exact ind_nn _

#print axioms lemma5_real
end
end SharpFlow.Choices
