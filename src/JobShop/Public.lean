import JobShop.PublicSchedule

/-! Transport the two promises and approximation guarantees to explicit
    two-lap tables. An external approximation has no access to the
    grouping, passes, candidates, tags, permutations, or target scale. -/

namespace JS.Public
noncomputable section
open JS.BoolSys
variable {m : ℕ} {rot : Bool} {ε : ℝ}

namespace Flat

def valid (X : Flat m) (rot : Bool) : Prop :=
  (∀ j a b i, ∃ z : ℕ, X.time j a b i = 2^z) ∧
  (rot = false → ∀ j, ∃ i, ∀ a b l, X.time j a b l ≠ 1 → l = i) ∧
  (rot = true → ∀ j k i l, ∃ e : Equiv.Perm (Fin X.k × Bool),
    ∀ u, X.time j u.1 u.2 i = X.time k (e u).1 (e u).2 l)

def feasible (X : Flat m) (c : ℝ) := 0 ≤ c ∧ ∃ S, X.Schedule S c

def unary (X : Flat m) : ℕ := ∑ j, ∑ a, ∑ b, ∑ i, X.time j a b i

theorem cast_schedule {X : Flat m} {S : X.Starts ℕ} {C : ℕ} (h : X.Schedule S C) :
    X.Schedule (fun j u => (S j u : ℝ)) (C : ℝ) := by
  refine ⟨fun _ _ => by positivity,?_,?_,?_⟩
  · intro j u
    exact_mod_cast h.done j u
  · intro j u v ha
    exact_mod_cast h.adjacent j u v ha
  · intro j l a c b d i ne
    exact_mod_cast h.disjoint j l a c b d i ne

end Flat

def visits (I : Instance m) (j : Fin (m*I.g)) :
    (Fin (Fintype.card (Blocks I)) × Bool) ≃ (Blocks I × Bool) :=
  Equiv.prodCongr (orderBlocks I.instanceData (orderJobs m I.g j)) (Equiv.refl _)

theorem table_time (I : Instance m) (j : Fin (m*I.g))
    (a : Fin (Fintype.card (Blocks I)) × Bool) (i : Fin m) :
    (flatten I).time j a.1 a.2 i = Route.dur I.instanceData (orderJobs m I.g j)
      (visits I j a).1 (visits I j a).2 i := rfl

theorem flatten_valid (I : Instance m) (h : I.valid rot) : (flatten I).valid rot := by
  obtain ⟨hp,hf,hr⟩ := h
  refine ⟨fun j a b i => hp (orderJobs m I.g j) (orderBlocks I.instanceData (orderJobs m I.g j) a) b i,?_,?_⟩
  · intro eq j
    exact ⟨(orderJobs m I.g j).1, fun a b i =>
      hf eq (orderJobs m I.g j) (orderBlocks I.instanceData (orderJobs m I.g j) a) b i⟩
  · intro eq j k i l
    obtain ⟨e,he⟩ := hr eq (orderJobs m I.g j) (orderJobs m I.g k) i l
    let w := (visits I j).trans (e.trans (visits I k).symm)
    refine ⟨w,fun u => ?_⟩
    refine (table_time I j u i).trans (Eq.trans ?_ (table_time I k (w u) l).symm)
    have eq' : visits I k (w u) = e (visits I j u) :=
      (visits I k).apply_symm_apply _
    rw [eq']
    exact he _

theorem unary_eq (I : Instance m) :
    (flatten I).unary = Route.unary I.instanceData I.R := by
  unfold Flat.unary Route.unary
  apply Fintype.sum_equiv (orderJobs m I.g)
  intro j
  apply Fintype.sum_equiv (orderBlocks (R := I.R) I.instanceData (orderJobs m I.g j))
  intro a
  rfl

theorem feasible_iff (I : Instance m) (c : ℝ) :
    (flatten I).feasible c ↔ I.feasible c :=
  and_congr_right fun _ => schedule_iff I c

theorem attained_iff (I : Instance m) (C : ℕ) :
    (∃ s, (flatten I).Schedule s C) ↔ I.attained C :=
  schedule_iff I C

/-- Comparison against every feasible makespan is equivalent to comparison
    against the minimum, without introducing an infimum into the reduction. -/
def Approx (m : ℕ) (rot : Bool) (ε : ℝ) (alg : Flat m → ℝ) : Prop :=
  ∀ X, X.valid rot → X.feasible (alg X) ∧
    ∀ c, X.feasible c → alg X ≤ (m-ε)*c

def lift (alg : Flat m → ℝ) (I : Instance m) : ℝ := alg (flatten I)

theorem to_internal {alg : Flat m → ℝ} (h : Approx m rot ε alg) :
    JS.Approx m rot ε (lift alg) := by
  intro I hv
  obtain ⟨hf,ha⟩ := h (flatten I) (flatten_valid I hv)
  refine ⟨(feasible_iff I _).mp hf, ?_⟩
  intro C hc
  obtain ⟨s,hs⟩ := (attained_iff I C).mpr hc
  exact ha C ⟨Nat.cast_nonneg C,_,Flat.cast_schedule hs⟩

/-- A solver whose domain requires positive dimensions can be extended
    by zero on the empty tables. -/
def PositiveApprox (m : ℕ) (rot : Bool) (ε : ℝ) (alg : Flat m → ℝ) : Prop :=
  ∀ X, 0 < X.n → 0 < X.k → X.valid rot → X.feasible (alg X) ∧
    ∀ c, X.feasible c → alg X ≤ (m-ε)*c

def withEmpty (alg : Flat m → ℝ) (X : Flat m) :=
  if 0 < X.n ∧ 0 < X.k then alg X else 0

theorem extend_positive {alg : Flat m → ℝ} (h : PositiveApprox m rot ε alg)
    (he : ε ≤ (m : ℝ)) : Approx m rot ε (withEmpty alg) := by
  intro X hv
  by_cases hp : 0 < X.n ∧ 0 < X.k
  · rw [withEmpty, if_pos hp]
    exact h X hp.1 hp.2 hv
  rw [withEmpty, if_neg hp]
  have empty (j : Fin X.n) (u : Op X.k m) : False :=
    hp ⟨Nat.zero_lt_of_lt j.isLt,Nat.zero_lt_of_lt u.1.isLt⟩
  exact ⟨⟨le_rfl,fun _ _ => 0,fun j u => (empty j u).elim,fun j u => (empty j u).elim,
    fun j u => (empty j u).elim,fun j _ a _ b _ i => (empty j (a,b,i)).elim⟩,
    fun _ hc => mul_nonneg (sub_nonneg.mpr he) hc.1⟩

end
end JS.Public

