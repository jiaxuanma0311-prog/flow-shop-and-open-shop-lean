import Gap
import OpenGlobal

/-! Rounding with integral processing times. Neither density nor a
common time grid is assumed of the ambient clock. -/
namespace FlowShop.Time
open FlowShop.Balance

/-- Transitivity, a natural time scale, and the compatibility of
advancing by an integral duration with integer lower bounds. -/
structure Clock (T : Type) [LE T] where
  tick : Nat → T
  add : T → Nat → T
  trans : ∀ {x y z : T}, x ≤ y → y ≤ z → x ≤ z
  embed : ∀ i j, tick i ≤ tick j ↔ i ≤ j
  advance : ∀ {i x p}, tick i ≤ x → tick (i+p) ≤ add x p

variable {T : Type} [LE T] (D : Clock T)

structure Timed (p : Matrix) (s : Nat → Nat → T) (m : Nat) (C : T) : Prop where
  base : ∀ i j, i < m → j < m → D.tick 0 ≤ s i j
  cap : ∀ i j, i < m → j < m → D.add (s i j) (p i j) ≤ C
  route : ∀ i k j, i < k → k < m → j < m → D.add (s i j) (p i j) ≤ s k j
  mutex : ∀ i j k, i < m → j < k → k < m → 0 < p i j → 0 < p i k →
    D.add (s i j) (p i j) ≤ s i k ∨ D.add (s i k) (p i k) ≤ s i j

/-- A schedule finishing strictly before tick n+1 rounds to an integral
schedule of length at most n, even when some visits are empty. -/
theorem round_down {p : Matrix} {s : Nat → Nat → T} {m n : Nat} {C : T}
    (h : Timed D p s m C) (limit : ¬ D.tick (n+1) ≤ C) : Sched p m n := by
  let B := fun i j k => (i < m → j < m → D.tick k ≤ s i j)
  let cuts := fun i j => OpenShop.Global.greatest_cut (B i j) (h.base i j) n
  let u := fun i j => Classical.choose (cuts i j)
  have ok : ∀ i j, B i j (u i j) ∧ u i j ≤ n ∧
      ∀ k, k ≤ n → B i j k → k ≤ u i j :=
    fun i j => Classical.choose_spec (cuts i j)
  have stop : ∀ i j, i < m → j < m → D.tick (u i j + p i j) ≤ D.add (s i j) (p i j) :=
    fun i j hi hj => D.advance ((ok i j).1 hi hj)
  have cap : ∀ i j, i < m → j < m → u i j + p i j ≤ n := by
    intro i j hi hj
    apply Nat.le_of_not_lt
    intro lt
    exact limit (D.trans ((D.embed _ _).2 lt)
      (D.trans (stop i j hi hj) (h.cap i j hi hj)))
  have advance : ∀ i j k l, i < m → j < m →
      D.add (s i j) (p i j) ≤ s k l → u i j + p i j ≤ u k l := by
    intro i j k l hi hj order
    exact (ok k l).2.2 _ (cap i j hi hj) (fun _ _ => D.trans (stop i j hi hj) order)
  refine ⟨u,cap,?_,?_⟩
  · intro i k j hik hk hj
    exact advance i j k j (by omega) hj (h.route i k j hik hk hj)
  · intro i j k hi hjk hk hp hq
    exact (h.mutex i j k hi hjk hk hp hq).imp
      (advance i j i k hi (by omega)) (advance i k i j hi hk)

theorem no_short {p : Matrix} {s : Nat → Nat → T} {m d Q : Nat} {C : T}
    (hard : ∀ n, 16*n ≤ d*Q → ¬ Sched p m n)
    (h : Timed D p s m C) : D.tick (d*Q / 16 + 1) ≤ C := by
  apply Classical.byContradiction
  intro lt
  exact hard _ (by omega : 16*(d*Q / 16) ≤ d*Q) (round_down D h lt)

/-- Concrete instance for arbitrary rational schedules represented in
units of 1/w. -/
def grid (w : Nat) (hw : 0 < w) : Clock Nat where
  tick i := i*w
  add x p := x + p*w
  trans := Nat.le_trans
  embed i j := ⟨fun h => Nat.le_of_mul_le_mul_right h hw, Nat.mul_le_mul_right _⟩
  advance := by
    intro i x p h
    rw [Nat.add_mul]
    exact Nat.add_le_add_right h _

theorem rational_no_short {p : Matrix} {s : Matrix} {m d Q c w : Nat} (hw : 0 < w)
    (hard : ∀ n, 16*n ≤ d*Q → ¬ Sched p m n)
    (h : Timed (grid w hw) p s m c) : d*Q*w < 16*c := by
  have stop : (d*Q/16+1)*w ≤ c := no_short (grid w hw) hard h
  have lt := Nat.mul_lt_mul_of_pos_right (show d*Q < 16*(d*Q/16+1) by omega) hw
  rw [Nat.mul_assoc 16] at lt
  omega

open FlowShop.OpenShop FlowShop.OpenShop.Global

theorem open_soundness {V C : Type} {i j k : C → V}
    {P : FlowShop.OpenShop.Global.Matrix} {s : Edge → T}
    (g : Contains P i j k)
    (base : ∀ e, 0 < P e → D.tick 0 ≤ s e)
    (finish : ∀ e, 0 < P e → ¬ D.tick 8 ≤ D.add (s e) (P e))
    (mutex : ∀ e f, Meet e f → 0 < P e → 0 < P f →
      D.add (s e) (P e) ≤ s f ∨ D.add (s f) (P f) ≤ s e) :
    Sat i j k := by
  let B := fun e t => 0 < P e → D.tick t ≤ s e
  apply soundness_cuts (B:=B) g
  refine ⟨base,?_,?_⟩
  · intro e t he h
    apply Nat.lt_of_not_le
    intro bad
    exact finish e he (D.trans ((D.embed _ _).2 bad) (D.advance (h he)))
  · intro e f h he hf
    rcases mutex e f h he hf with a | b
    · exact Or.inl fun _ bound _ => D.trans (D.advance (bound he)) a
    · exact Or.inr fun _ bound _ => D.trans (D.advance (bound hf)) b

end FlowShop.Time
