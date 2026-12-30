import JobShop.Reduction

/-! The input size for MBD26 is variables plus clauses. PCP clause indices
    preserve multiplicity. The count after cleaning need not grow with N. -/
set_option maxHeartbeats 400000
namespace JS
open BoolSys Asympt
open scoped Classical
noncomputable section

structure CNF where
  V : Type
  E : Type
  varFin : Fintype V
  clsFin : Fintype E
  row : E → Raw V

attribute [instance] CNF.varFin CNF.clsFin
def CNF.vars (x : CNF) := Fintype.card x.V
def CNF.clauses (x : CNF) := Fintype.card x.E

def CNF.N (x : CNF) := x.vars + x.clauses
def CNF.Sat (x : CNF) := ∃ z, ∀ e, (x.row e).holds z

/-- Mathematical guarantees of DM18 Theorem 6. The input clause bound
has been weakened to N. Runtime is separate from these guarantees. -/
structure PCP where
  out : CNF → CNF
  Δ : ℕ
  γ : ℝ
  pos : 0 < γ
  c : ℕ
  K : ℝ
  size : ∀ x, 4 ≤ x.N → ((out x).clauses : ℝ) ≤ K*x.N*Real.logb 2 x.N ^ c
  degree : ∀ x v, (Finset.univ.filter fun e => ∃ i, (((out x).row e).lit i).1 = v).card ≤ Δ
  equiv : ∀ x, (out x).Sat ↔ x.Sat
  sound : ∀ x, ¬ x.Sat → ∀ z, γ * (out x).clauses ≤
    ((Finset.univ.filter fun e => ¬((out x).row e).holds z).card : ℝ)

variable {m d : ℕ} {η ε : ℝ} {rot : Bool}

inductive Step (m : ℕ) where
  | direct : Bool → Step m
  | call : ℕ → Instance m → Step m

def Step.run (η : ℝ) (alg : Instance m → ℝ) : Step m → Bool
  | .direct b => b
  | .call _ I => decide (alg I < (1-3*η)*m*I.scale)

def Step.weight : Step m → ℕ
  | .direct _ => 1
  | .call M I => I.cost M

/-- The actual branch conditions, including the bounded-M fallback. -/
inductive Prepared (P : PCP) (m d : ℕ) (rot : Bool) (η : ℝ) (x : CNF) : Step m → Prop
  | empty (e : (P.out x).E) (h : ((P.out x).row e).width = 0) :
      Prepared P m d rot η x (.direct false)
  | small (hn : ∀ e, 0 < ((P.out x).row e).width)
      (h : Fintype.card (Raw.Kept (P.out x).row) < limit m d P.Δ η) :
      Prepared P m d rot η x
        (.direct (decide (BoolSys.search (Raw.clean (P.out x).row hn)).Nonempty))
  | large (hn : ∀ e, 0 < ((P.out x).row e).width)
      (h : limit m d P.Δ η ≤ Fintype.card (Raw.Kept (P.out x).row))
      (I : Instance m)
      (good : GapWithSize (Raw.clean (P.out x).row hn) rot d P.Δ P.γ η I) :
      Prepared P m d rot η x (.call (Fintype.card (Raw.Kept (P.out x).row)) I)

def plan (P : PCP) (m d : ℕ) (rot : Bool) (η : ℝ) (x : CNF) : Step m :=
  if hn : ∀ e, 0 < ((P.out x).row e).width then
    let φ := Raw.clean (P.out x).row hn
    let M := Fintype.card (Raw.Kept (P.out x).row)
    if limit m d P.Δ η ≤ M then .call M (construct φ m d P.Δ η rot)
    else .direct (decide (BoolSys.search φ).Nonempty)
  else .direct false

theorem prepare (P : PCP) (rot : Bool) (hm : 0 < m) (hd : 0 < d)
    (hη : 0 < η) (h1 : η ≤ 1) (hlen : lengthOK P.Δ d m η P.γ) (x : CNF) :
    Prepared P m d rot η x (plan P m d rot η x) := by
  unfold plan
  by_cases hn : ∀ e, 0 < ((P.out x).row e).width
  · rw [dif_pos hn]
    dsimp only
    by_cases h : limit m d P.Δ η ≤ Fintype.card (Raw.Kept (P.out x).row)
    · rw [if_pos h]
      have hI := reduction (φ:=Raw.clean (P.out x).row hn) (Δ:=P.Δ) rot hm hη h1 hd hlen
        (Raw.preserves_occ (ψ:=(P.out x).row) hn (P.degree x)) (Raw.cover hn) h
      exact .large hn h _ hI
    · rw [if_neg h]
      exact .small hn (lt_of_not_ge h)
  · rw [dif_neg hn]
    push_neg at hn
    obtain ⟨e,he⟩ := hn
    exact .empty e (by omega)

variable {P : PCP} {x : CNF} {s : Step m}

theorem Prepared.correct (h : Prepared P m d rot η x s)
    {alg : Instance m → ℝ} (ha : Approx m rot ε alg)
    (he : ε < (m:ℝ)-1) (hs : suitable m η ε) :
    s.run η alg = true ↔ x.Sat := by
  cases h with
  | empty e h =>
    have no : ¬ x.Sat := by
      intro sat
      obtain ⟨z,hz⟩ := (P.equiv x).mpr sat
      exact Raw.empty _ h z (hz e)
    simp [Step.run,no]
  | small hn _ =>
    simp only [Step.run,decide_eq_true_eq]
    exact (small_instance hn).trans (P.equiv x)
  | large hn _ I good =>
    have yn : (∃ z, ∀ e, (Raw.clean (P.out x).row hn e).holds z) ∨ Gap (Raw.clean (P.out x).row hn) P.γ := by
      by_cases y : x.Sat
      · exact .inl ((Raw.preserves_sat (ψ:=(P.out x).row) hn).mpr ((P.equiv x).mpr y))
      · apply Or.inr
        apply Raw.preserves_gap (ψ:=(P.out x).row) hn P.pos.le
        exact P.sound x y
    simp only [Step.run,decide_eq_true_eq]
    exact (distinguish (I:=I) ha he hs good.2.1 yn).trans
      ((Raw.preserves_sat (ψ:=(P.out x).row) hn).trans (P.equiv x))

def rate (P : PCP) (m d : ℕ) (η : ℝ) (r : ℕ) :=
  timeCoeff m d P.Δ η r * capTwo P.K (1+m.factorial) d P.c

theorem Prepared.size_bound (h : Prepared P m d rot η x s)
    (hd : 0 < d) (hn : 4 ≤ x.N) (r : ℕ) :
    (s.weight : ℝ)^r ≤ (2:ℝ)^(rate P m d η r * (x.N:ℝ)^(1-tau d)) := by
  have hc : 0 ≤ timeCoeff m d P.Δ η r := Size.coeff_nonneg _ _ _ _ _ _ _
  have a : 0 ≤ rate P m d η r :=
    mul_nonneg hc (capTwo_pos hd (by positivity) P.K P.c).le
  have direct : (1:ℝ)^r ≤ (2:ℝ)^(rate P m d η r * (x.N:ℝ)^(1-tau d)) := by
    rw [one_pow]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  cases h with
  | empty => simpa [Step.weight] using direct
  | small => simpa [Step.weight] using direct
  | large hn' l I good =>
    have hM := (le_max_left 2 _).trans l
    have hpcp := (Nat.cast_le (α:=ℝ) |>.mpr (Raw.card_kept (P.out x).row))
    change (Fintype.card (Raw.Kept (P.out x).row) : ℝ) ≤ (P.out x).clauses at hpcp
    exact Size.after_pcp (by omega) hd (by exact_mod_cast hn : (4:ℝ) ≤ x.N)
      (hpcp.trans (P.size x hn)) m good.1 hc (good.2.2 r)

end
end JS
