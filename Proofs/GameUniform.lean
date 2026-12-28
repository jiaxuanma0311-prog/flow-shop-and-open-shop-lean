import GamePrime

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

/- Uniform edge sampling with literal edge multiplicities. -/
variable {E Y X I J S L K : Type} [Fintype E] [Nonempty E] [Fintype Y]
structure Projection (E X Y L S : Type) where
  left : E → X
  right : E → Y
  valid : X → L → Prop
  proj : E → L → S
  onto : Function.Surjective right

namespace Projection
variable (G : Projection E X Y L S)

def Sound (v : ℝ) := ∀ (a : X → L) (b : Y → S), (∀ x, G.valid x (a x)) →
  avg (fun e => ind (b (G.right e) = G.proj e (a (G.left e)))) ≤ v

def deg (y : Y) : ℝ := ∑ e, ind (G.right e = y)
def prob (y : Y) := G.deg y / cardR E
def inc (y : Y) (e : E) := ind (G.right e = y) / G.deg y

omit [Nonempty E] [Fintype Y] in
theorem pos (y : Y) : 0 < G.deg y := by
  obtain ⟨e,he⟩ := G.onto y
  exact lt_of_lt_of_le (show 0 < ind (G.right e = y) by simp [ind,he])
    (Finset.single_le_sum (f:=fun e => ind (G.right e = y))
      (fun _ _ => ind_nn _) (Finset.mem_univ e))

theorem prob_total : ∑ y, G.prob y = 1 := by
  unfold prob deg
  rw [←Finset.sum_div,Finset.sum_comm]
  have a : ∀ e, ∑ y, ind (G.right e = y) = 1 := by intro e; simp [ind]
  simp_rw [a]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact div_self (card_pos E).ne'

omit [Nonempty E] [Fintype Y] in
theorem inc_total (y : Y) : ∑ e, G.inc y e = 1 := by
  unfold inc
  rw [← Finset.sum_div]
  exact div_self (G.pos y).ne'

theorem uniform (f : Y → E → ℝ) :
    ∑ y, G.prob y * ∑ e, G.inc y e * f y e = avg (fun e => f (G.right e) e) := by
  unfold prob inc avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (G.right e)]
  · have h := G.pos (G.right e)
    rw [show ind (G.right e = G.right e) = 1 by simp [ind]]
    field_simp [h.ne',(card_pos E).ne']
    ring
  · intro y _ hy
    simp [ind,Ne.symm hy]
  · simp

variable [Field K]
structure Encoding (K I J : Type) [Field K] where
  C : X → Circuit I
  o : I
  idx : E → J → I
  exposes : ∀ e i, (C (G.left e)).bit i → ∃ j, idx e j = i
  read : Y → (J → K) → S
  fallback : X → I → K
  valid : ∀ x, Valid (C x) o (fallback x)
  decode : X → (I → K) → L
  legal : ∀ x z, Valid (C x) o z → G.valid x (decode x z)
  projection : ∀ e z, Valid (C (G.left e)) o z →
    read (G.right e) (z ∘ idx e) = G.proj e (decode (G.left e) z)

variable (V : G.Encoding K I J)
def model : Model K X Y E I J S where
  p := G.prob
  p_nn := fun y => div_nonneg (G.pos y).le (card_pos E).le
  p_sum := G.prob_total
  w := G.inc
  w_nn := fun y _ => div_nonneg (ind_nn _) (G.pos y).le
  w_sum := G.inc_total
  src := fun _ => G.left
  C := V.C
  o := V.o
  idx := fun _ => V.idx
  exposes := fun _ => V.exposes
  project := V.read
  fallback := V.fallback
  valid := V.valid

theorem transfer {v : ℝ} (h : G.Sound v) : (G.model V).ValueLE v := by
  intro a b good
  have k (x : X) : Valid (V.C x) V.o (a x) := good x
  have est := h (fun x => V.decode x (a x)) b (fun x => V.legal x (a x) (k x))
  change ∑ y, G.prob y * ∑ e, G.inc y e * ind (b y = V.read y (a (G.left e) ∘ V.idx e)) ≤ v
  rw [G.uniform (fun y e => ind (b y = V.read y (a (G.left e) ∘ V.idx e)))]
  have e (f : E) := V.projection f _ (k (G.left f))
  simp_rw [e]
  exact est

variable [Fintype X] [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
  [Fintype S] [Nonempty S] {P : ℕ} [Fact P.Prime]

theorem lemma4_uniform (B : G.Encoding (ZMod P) I J) (sound : G.Sound (1 / (P:ℝ)^2))
    (mu : Fin P → X → (Slot B.o → ZMod P) → ℝ)
    (hn : ∀ i x d, 0 ≤ mu i x d) (hm : ∀ i x, ∑ d, mu i x d ≤ 1) :
    ∃ y u, ∀ i, (∑ e, G.inc y e * ∑ d, mu i (G.left e) d *
       ind (orthogonal d (W B.o (B.C (G.left e)) (B.idx e) u))) ≤ 3 / (P:ℝ) :=
  prime_game (G.model B) (G.transfer B sound) mu hn hm

#print axioms lemma4_uniform
end Projection

end
end FlowShop.Game
