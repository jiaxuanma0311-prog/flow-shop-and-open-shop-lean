import ProductDelay
import WindowTiming
namespace SharpFlow
open FlowShop FlowShop.Walk Finset Routes
open scoped Classical
noncomputable section
variable {X Z : Type}
namespace Inner

/-- Letter at a position of a fixed port walk. -/
def letter (step : X → Z → X) :
    (t : ℕ) → X → (Fin t → Z) → ℕ → X
  | _, x, _, 0 => x
  | 0, x, _, _+1 => x
  | t+1, x, z, i+1 => letter step t (step x (z 0)) (fun j => z j.succ) i

theorem meets (step : X → Z → X) (A : ℕ → X → Bool) (t i : ℕ) (x : X) (z : Fin t → Z)
    (good : ∀ j, j < t+1 → A (i+j) (letter step t x z j) = true) :
    hits step A t i x z = true := by
  induction t generalizing i x with
  | zero => simpa [hits,letter] using good 0 (by omega)
  | succ t ih =>
    rw [hits,Bool.and_eq_true]
    refine ⟨by simpa [letter] using good 0 (by omega),?_⟩
    apply ih
    intro j hj
    have g := good (j+1) (by omega)
    rwa [letter, show i+(j+1)=i+1+j by omega] at g

/-- The pass predicate can be computed independently of a slot
    sequence. Each scheduled traversal generates a sequence witness. -/
def Traversed {t : ℕ} (step : X → Z → X) (W L : ℕ)
    (pass : ℕ → ℕ → X → Bool) (u : Paths X Z t) :=
  ∃ a b : ℕ → ℕ,
    (∀ i, i < t+1 → a i < b i ∧ b i ≤ W*L) ∧
    (∀ i j, i < j → j < t+1 → b i ≤ a j) ∧
    (∀ i, i < t+1 → ∀ w, w < W → w*L ≤ a i → b i ≤ (w+1)*L →
      pass i w (letter step t u.1 u.2 i) = true)

theorem sequence_of_times {t W L : ℕ} {step : X → Z → X} (l : 0 < L)
    {pass : ℕ → ℕ → X → Bool} {u : Paths X Z t} (v : Traversed step W L pass u) :
    ∃ f : Fin (t+1) → Fin W, Monotone f ∧ allHits step (target pass f) t u = true := by
  obtain ⟨a,b,ok,prog,within⟩ := v
  obtain ⟨f,mono,yes⟩ := partition a b l ok prog
  refine ⟨f,mono,meets step _ t 0 u.1 u.2 ?_⟩
  intro j hj
  rw [Nat.zero_add,target]
  split
  next e =>
    obtain ⟨q,r⟩ := yes _ hj e
    exact within _ hj _ (by rw [tick,dif_pos hj]; exact Fin.isLt _) q r
  · rfl
end Inner

variable {B U : Type} [Fintype B] [Nonempty B] [Fintype U]
variable [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]
variable {m n t C p d L : ℕ}

/-- All remaining density inputs are single-letter estimates for
    selected sublines. No distributional independence of successive
    positions or union bound over schedules is assumed. -/
theorem from_pass (r : Routes m n (t+1)) (s : Grid) (run : Compose.Schedule r.matrix s m n C)
    (big : 512 ≤ t+1) (len : 0 < L)
    (inner : X → Z → X) (outer : (B × Paths X Z t) → U → (B × Paths X Z t))
    (ih : Mixing (transition inner) (1/32)) (oh : Mixing (transition outer) (1/32))
    (b : Lines r outer) (G : ℕ → Finset B) (many : ∀ i, i < t+1 → 3/4 ≤ freq (G i))
    (pass : ℕ → B → ℕ → ℕ → X → Bool)
    (best : ℕ → B → ℕ → ℝ) (nn : ∀ i v j, 0 ≤ best i v j)
    (low : ∀ i, i < t+1 → ∀ v ∈ G i, ∑ j ∈ range (t+1), best i v j ≤ (↑(t+1:ℕ):ℝ)/8)
    (mass : ∀ i, i < t+1 → ∀ v ∈ G i, ∀ j, j < t+1 → ∀ w, w < (t+1)/256 →
      density (pass i v j w) ≤ 7/8 + best i v j/8)
    (times : ∀ i, i < t+1 → ∀ v ∈ G i,
      ∀ u ∈ allowed (b.misses s (p*((t+1)/256)^2*volume m n (t+1)) (4*d) i) v,
      Inner.Traversed inner ((t+1)/256) L (pass i v) u) :
    p * (t+1)^3 * volume m n (t+1) < (4*d*512^2)*C := by
  apply from_targets r s run big inner outer ih oh b G many (fun i v => Inner.target (pass i v))
  · intro i hi v hv f hf
    have z := Inner.target_bound (pass i v) (best i v) (nn i v) (low i hi v hv)
      (by omega) (mass i hi v hv) f (mem_filter.mp hf).2
    push_cast at z
    exact z
  · exact fun i hi v hv u hu => Inner.sequence_of_times len (times i hi v hv u hu)
end
end SharpFlow
