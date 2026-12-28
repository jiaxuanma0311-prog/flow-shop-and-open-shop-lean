import GapGameDegree

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable {V : Type} (φ : (V → Bool) → Bool)

/-- The single-check game has exactly one edge per variable. Use a dummy
    variable if necessary. -/
def initial (φ : (V → Bool) → Bool) : Projection V Unit V (V → Bool) Bool where
  left _ := ()
  right := id
  valid _ a := φ a = true
  proj e a := a e
  onto := Function.surjective_id

def Sat (φ : (V → Bool) → Bool) := ∃ a, φ a = true

def Separation [Fintype E] (t : ℕ) :=
  (Sat φ → G.Perfect) ∧ (¬ Sat φ → G.RobustSound (1/(t:ℝ)^2))

theorem start [Fintype V] (t : ℕ) : (initial φ).Separation φ t := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨fun _ => a,a,fun _ => h,fun _ => rfl⟩
  · intro h a b
    have bad (e : V) : ¬ (initial φ).validHit e (a ((initial φ).left e))
        (b ((initial φ).right e)) := fun he => h ⟨a (),he.1⟩
    simp only [ind,if_neg (bad _),avg,Finset.sum_const_zero,zero_div]
    positivity

theorem next_scale {u d : ℕ} (hu : 0 < u) (small : d + 4 ≤ u^4)
    (q : ℝ) (hq : (u:ℝ)^8 ≤ q) :
    3 / (u:ℝ)^8 + 1 / ((u:ℝ)^8)^2 + (d:ℝ)/q ≤ (1 / (u:ℝ)^2)^2 := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have dim : (d:ℝ) + 4 ≤ (u:ℝ)^4 := by exact_mod_cast small
  have ub : 1 ≤ (u:ℝ)^8 := by exact_mod_cast (show 1 ≤ u^8 from Nat.one_le_pow _ _ hu)
  have u8 : 0 < (u:ℝ)^8 := pow_pos hu' _
  have a := div_le_div_of_nonneg_left (Nat.cast_nonneg d) u8 hq
  have b := one_div_le_one_div_of_le u8 (show (u:ℝ)^8 ≤ ((u:ℝ)^8)^2 by nlinarith)
  refine le_trans (add_le_add (add_le_add le_rfl b) a) ?_
  rw [←add_div,←add_div,div_pow,one_pow,← pow_mul,show 2 * 2 = 4 by rfl]
  have h : 3 + 1 + (d:ℝ) ≤ (u:ℝ)^4 := by linarith
  refine le_trans (div_le_div_of_nonneg_right h u8.le) (le_of_eq ?_)
  field_simp
  ring

variable {R A Z Dg : Type} [Fintype E] [Nonempty E] [Fintype X]
    [Fintype R] [Nonempty R] [Fintype J] [Nonempty J] [Fintype A] [Nonempty A]
    [Fintype Z] [Fintype Dg] [Nonempty Dg] [Field K] [Fintype K]

/-- All hypotheses here are local. No composed value, incidence distribution
    or intermediate gap is an input. -/
structure Round (G : Projection E X Y L S) (u : ℕ)
    (D : G.Decoder R J A Z)
    (step : ∀ y, D.compose.Incoming y → Dg → D.compose.Incoming y)
    (code : A → Polynomial K) (d : ℕ) : Prop where
  positive : 0 < u
  perfect : D.PerfectDecode
  local_list : D.Robust (u^8)
  spectral : ∀ y (f : D.compose.Incoming y → ℝ),
    avg (fun z => avg (fun r => f (step y z r)) ^ 2) ≤
    avg f ^ 2 + 1 / ((u:ℝ)^8)^2 * avg (fun z => f z ^2)
  inj : Function.Injective code
  short : ∀ s, (code s).natDegree ≤ d
  small : d + 4 ≤ u ^ 4
  field_size : (u:ℝ)^8 ≤ cardR K

variable {G φ} {u d : ℕ} {D : G.Decoder R J A Z}
    {step : ∀ y, D.compose.Incoming y → Dg → D.compose.Incoming y}
    {code : A → Polynomial K}

theorem Round.advance (r : G.Round u D step code d) (old : G.Separation φ (u^8)) :
    (D.compose.reduced step code).Separation φ u := by
  constructor
  · exact fun h => D.compose.reduced_perfect step code (D.complete r.perfect (old.1 h))
  intro h a b
  have dec := D.sound (pow_pos r.positive 8) (old.2 h) r.local_list
  have red := D.compose.reduced_sound step code dec (by positivity) r.spectral r.inj r.short a b
  rw [Nat.cast_pow] at red
  exact le_of_sq_le_sq (red.trans (next_scale r.positive r.small _ r.field_size)) (by positivity)

/-- An arbitrary number of rounds with changing alphabets, edge types, and
    label types. This records supplied local constructions, not their values. -/
inductive Built (φ : (V → Bool) → Bool) :
    {E X Y L S : Type} → [Fintype E] → Projection E X Y L S → ℕ → Prop where
  | start [Fintype V] (t : ℕ) : Built φ (initial φ) t
  | grow {E X Y L S R J A Z Dg K : Type}
      [Fintype E] [Nonempty E] [Fintype X]
      [Fintype R] [Nonempty R] [Fintype J] [Nonempty J] [Fintype A] [Nonempty A]
      [Fintype Z] [Fintype Dg] [Nonempty Dg] [Field K] [Fintype K]
      {G : Projection E X Y L S} {u d : ℕ} {D : G.Decoder R J A Z}
      {step : ∀ y, D.compose.Incoming y → Dg → D.compose.Incoming y}
      {code : A → Polynomial K}
      (before : Built φ G (u^8)) (r : G.Round u D step code d) :
      Built φ (D.compose.reduced step code) u

omit [Fintype X] [Nonempty E] in
theorem Built.separates (chain : Built φ G u) : G.Separation φ u := by
  induction chain with
  | start t => exact FlowShop.Game.Projection.start φ t
  | grow _ r ih => exact r.advance ih

#print axioms Round.advance
#print axioms Built.separates

end
end FlowShop.Game.Projection
