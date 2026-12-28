import RouteTimes

namespace SharpFlow
open FlowShop FlowShop.Compose FlowShop.Walk Finset Window
open scoped Classical
noncomputable section

namespace Inner
variable {Y U : Type}
theorem word_ports {t : ℕ} {step : Y → U → Y} (x : ℕ → Y)
    (word : Word step (t+1) x) :
    ∃ z : Fin t → U, ∀ i, i < t+1 → letter step t (x 0) z i = x i := by
  induction t generalizing x with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    intro i hi
    rw [show i = 0 by omega,letter]
  | succ t ih =>
    obtain ⟨u,h⟩ := word 0 (by omega)
    obtain ⟨z,e⟩ := ih (fun i => x (i+1)) (fun i g => word (i+1) (by omega))
    refine ⟨Fin.cons u z,?_⟩
    rintro (_|i) hi
    · rw [letter]
    · simp only [letter,Fin.cons_zero,Fin.cons_succ,h]
      exact e _ (by omega)
end Inner

private theorem not_mem {B Y : Type} [Fintype Y] {H : Finset (B × Y)} {v : B} {u : Y}
    (h : u ∈ allowed H v) : (v,u) ∉ H := (mem_filter.mp h).2

namespace Choices
variable {n t : ℕ} (a : Choices n (t+1)) (all : a.fullSpectrum)
variable {B U X Z Ω : Type} (inner : X → Z → X)
  (outer : (B × Paths X Z t) → U → (B × Paths X Z t))
  (path : ∀ e, Ω → Fin (lengthAt (t+1) e) → ℕ)
  (code : ℕ → B → ℕ → X → ℕ × ℕ × Ω)

/-- The enumeration premise is purely combinatorial. It need only
    cover the outer walks belonging to one fixed test. -/
def represents := ∀ u : Paths (B × Paths X Z t) U t,
  ∃ j, j < n ∧ ∀ i, i < t+1 → ∀ k, k < t+1 →
    let b := Inner.letter outer t u.1 u.2 i
    let c := code i b.1 k (Inner.letter inner t b.2.1 b.2.2 k)
    a.line ⟨j,i,k,0⟩ = c.1 ∧ a.exp j i k = c.2.1 ∧
    ∀ h : Fin (lengthAt (t+1) c.2.1), a.path j i k h.val = path c.2.1 c.2.2 h

def token (s : Grid) (D W L : ℕ) (i : ℕ) (v : B) (k w : ℕ) (x : X) : Bool :=
  let c := code i v k x
  decide (a.passes all path s c.1 D (i*(W*L)+w*L) L c.2.1 c.2.2)

variable [Fintype B] [Nonempty B] [Fintype U]
  [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z]

theorem avoid
    (ih : Mixing (transition inner) (1/32)) (oh : Mixing (transition outer) (1/32))
    {L W : ℕ} (len : 0 < L) (size : 256*W ≤ t+1) (pos : 1 ≤ W)
    (G : ℕ → Finset B) (many : ∀ i, i < t+1 → 3/4 ≤ freq (G i))
    (pass : ℕ → B → ℕ → ℕ → X → Bool)
    (best : ℕ → B → ℕ → ℝ) (nn : ∀ i v j, 0 ≤ best i v j)
    (low : ∀ i, i < t+1 → ∀ v ∈ G i, ∑ j ∈ range (t+1), best i v j ≤ (↑(t+1:ℕ):ℝ)/8)
    (mass : ∀ i, i < t+1 → ∀ v ∈ G i, ∀ j, j < t+1 → ∀ w, w < W →
      density (pass i v j w) ≤ 7/8 + best i v j/8) :
    ∃ x, Word outer (t+1) x ∧ ∀ i, i < t+1 →
      ¬Inner.Traversed inner W L (pass i (x i).1) (x i).2 := by
  let H (i : ℕ) := univ.filter fun b : B × Paths X Z t =>
    ¬Inner.Traversed inner W L (pass i b.1) b.2
  have dense (i) (hi : i < t+1) : 1/4 ≤ freq (H i) := by
    apply product_misses _ (G i) (many i hi)
    intro v hv
    apply Inner.traversal size pos inner ih (Inner.target (pass i v))
    · intro f hf
      have z := Inner.target_bound (pass i v) (best i v) (nn i v) (low i hi v hv)
        size (mass i hi v hv) f (mem_filter.mp hf).2
      push_cast at z
      exact z
    · intro u hu
      have good := not_mem hu
      simp only [H,mem_filter,mem_univ,true_and,not_not] at good
      exact Inner.sequence_of_times len good
  obtain ⟨x,h,v⟩ := hit outer oh H (by omega) dense
  exact ⟨x,h,fun i hi => (mem_filter.mp (v i hi)).2⟩

omit [Fintype B] [Nonempty B] [Fintype U] [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] in
theorem forced {s : Grid} {D W L C : ℕ} (hd : 0 < D)
    (run : Schedule (a.routes all).matrix s a.count n C)
    (jobs : a.represents inner outer path code)
    (x : ℕ → B × Paths X Z t) (word : Word outer (t+1) x)
    (miss : ∀ i, i < t+1 → ¬Inner.Traversed inner W L
      (a.token all path code s D W L i (x i).1) (x i).2) :
    (t+1)*(W*L) < D*C := by
  obtain ⟨z,eq⟩ := Inner.word_ports x word
  obtain ⟨j,hj,choices⟩ := jobs ⟨x 0,z⟩
  have link (i) (hi : i < t+1) (k) (hk : k < t+1) (w) (_ : w < W)
      (inWindow : a.within all s j i k D (i*(W*L)+w*L) L) :
      a.token all path code s D W L i (x i).1 k w
        (Inner.letter inner t (x i).2.1 (x i).2.2 k) = true := by
    have h := choices i hi k hk
    dsimp only at h
    rw [eq i hi] at h
    unfold token
    exact decide_eq_true ⟨j,i,k,hj,hi,hk,h.1,h.2.1,h.2.2,inWindow⟩
  have late (i) (hi : i < t+1) : (i+1)*(W*L) < a.stop all s D j i t := by
    induction i with
    | zero =>
      by_contra! le
      exact miss _ hi (a.traverse all hd run hj hi _ _ _ (link _ hi) (by simp) le)
    | succ i ih =>
      have prev := ih (by omega)
      have progress := a.advance all (D:=D) run hj (show i < t+1 by omega)
        (Nat.lt_succ_self t) hi (Nat.succ_pos t) (Or.inl (Nat.lt_succ_self _))
      by_contra! le
      exact miss _ hi (a.traverse all hd run hj hi _ _ _ (link _ hi)
        (prev.le.trans progress) le)
  have h := Nat.lt_succ_self t
  exact (late t h).trans_le (Nat.mul_le_mul_left _ (run.cap _ _
    (a.atMachine_ok hj h h (a.tail_lt j t t)).1 hj))

end Choices
end
end SharpFlow

