import GameRound

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

/-- Every edge occurrence, including a repeated occurrence, gets its own index. -/
def parallel (n : ℕ) : Projection (Fin n → E) (Fin n → X) (Fin n → Y)
    (Fin n → L) (Fin n → S) where
  left e i := G.left (e i)
  right e i := G.right (e i)
  proj e a i := G.proj (e i) (a i)
  valid x a := ∀ i, G.valid (x i) (a i)
  onto y := ⟨fun i => (G.onto (y i)).choose,
    funext (fun i => (G.onto (y i)).choose_spec)⟩

def Perfect : Prop := ∃ (a : X → L) (b : Y → S),
    (∀ x, G.valid x (a x)) ∧ ∀ e, G.proj e (a (G.left e)) = b (G.right e)

theorem parallel_perfect (n : ℕ) (h : G.Perfect) : (G.parallel n).Perfect := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨fun x i => a (x i), fun y i => b (y i), fun x i => ha (x i),
    fun e => funext (fun i => hb (e i))⟩

variable [Fintype E]

/-- Replacing illegal labels at vertices never loses a previously accepted edge. -/
theorem robust_iff [Nonempty E] {v : ℝ} (inhabited : ∀ x, ∃ a, G.valid x a) :
    G.RobustSound v ↔ G.Sound v := by
  constructor
  · intro h a b valid
    refine le_trans (avg_mono ?_) (h a b)
    intro e
    exact ind_mono fun hit => ⟨valid _,hit.symm⟩
  · intro h a b
    let a' (x : X) := if G.valid x (a x) then a x else (inhabited x).choose
    have legal (x : X) : G.valid x (a' x) := by
      unfold a'
      split
      · assumption
      · exact (inhabited x).choose_spec
    refine le_trans (avg_mono ?_) (h a' b legal)
    intro e
    apply ind_mono
    intro h
    simp only [a', if_pos h.1, h.2]

/-- Numerical step after applying the Dinur--Steurer repetition bound. -/
theorem repeated_sound {w P z : ℕ} (pos : 0 < P) (hw : P ≤ w ^ z)
    (ds : (G.parallel (4*z)).Sound ((4 / (2*(w:ℝ))^2) ^ z)) :
    (G.parallel (4*z)).Sound (1 / (P:ℝ)^2) := by
  intro a b valid
  refine le_trans (ds a b valid) ?_
  have h : (P:ℝ) ≤ (w:ℝ)^z := by exact_mod_cast hw
  rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num,
    show (4:ℝ) / (4 * (w:ℝ)^2) = 1 / (w:ℝ)^2 by
      rw [← mul_div_mul_left 1 ((w:ℝ)^2) (show (4:ℝ) ≠ 0 by norm_num),mul_one],
    div_pow, one_pow, pow_right_comm]
  exact one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr pos) _) (pow_le_pow_left₀ (by positivity) h 2)

/-- A bijective list of slots is unnecessary. Unused slots hold zeros. -/
structure Ports (d : ℕ) where
  l : E → Fin d
  r : E → Fin d
  luniq : ∀ e f, G.left e = G.left f → l e = l f → e = f
  runiq : ∀ e f, G.right e = G.right f → r e = r f → e = f

theorem ports_exist {d : ℕ}
    (hl : ∀ x, Fintype.card {e // G.left e = x} ≤ d)
    (hr : ∀ y, Fintype.card {e // G.right e = y} ≤ d) :
    Nonempty (G.Ports d) := by
  have em {A : Type} (f : E → A) (h : ∀ x, Fintype.card {e // f e = x} ≤ d) :
      ∃ g : E → Fin d, ∀ e e', f e = f e' → g e = g e' → e = e' := by
    let ix (x : A) : {e // f e = x} ↪ Fin d :=
      (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h x)).some
    refine ⟨fun e => ix (f e) ⟨e,rfl⟩,?_⟩
    intro e e' he
    have eq : ix (f e') ⟨e',rfl⟩ = ix (f e) ⟨e',he.symm⟩ := by
      generalize f e = x at *
      subst x
      rfl
    change ix (f e) ⟨e,rfl⟩ = ix (f e') ⟨e',rfl⟩ → _
    rw [eq]
    exact fun hh => congrArg Subtype.val ((ix (f e)).injective hh)
  obtain ⟨l,lh⟩ := em G.left hl
  obtain ⟨r,rh⟩ := em G.right hr
  exact ⟨l,r,lh,rh⟩
#print axioms repeated_sound

end
end FlowShop.Game.Projection
