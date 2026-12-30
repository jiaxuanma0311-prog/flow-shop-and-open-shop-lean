import JobShop.Public

/-! Real makespans on explicit tables, including the endpoint at OPT. -/

namespace JS.Public
noncomputable section
variable {m k : ℕ} {rot : Bool} {ε : ℝ}

theorem route_mod (u : Op k m) : serial u % m = u.2.2.val := by
  obtain ⟨a,b,i⟩ := u
  rw [serial_formula]
  simp [Nat.mod_eq_of_lt i.isLt]

namespace Flat
variable {X : Flat m}

theorem floor_schedule {S : X.Starts ℝ} {C : ℝ} (h : X.Schedule S C) :
    X.Schedule (fun j u => ⌊S j u⌋₊) ⌊C⌋₊ := by
  have fl {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (he : x+n ≤ y) : ⌊x⌋₊ + n ≤ ⌊y⌋₊ := by
    rw [← Nat.floor_add_natCast hx n]
    exact Nat.floor_mono he
  refine ⟨fun _ _ => Nat.zero_le _, ?_, ?_, ?_⟩
  · intro j u
    simpa using fl (h.nn j u) (h.done j u)
  · intro j u v h'
    simpa using fl (h.nn j u) (h.adjacent j u v h')
  · intro j l a c b d i ne
    rcases h.disjoint j l a c b d i ne with e|e
    · left
      simpa using fl (h.nn j (a,b,i)) e
    · right
      simpa using fl (h.nn l (c,d,i)) e

theorem minimum {v : ℝ} (hv : X.feasible v) :
    ∃ C : ℕ, IsLeast {t : ℝ | X.feasible t} (C : ℝ) := by
  classical
  obtain ⟨_,s,hs⟩ := hv
  have h : ∃ n : ℕ, ∃ S, X.Schedule S n := ⟨_,_,floor_schedule hs⟩
  obtain ⟨S,hS⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ⟨Nat.cast_nonneg _,_,cast_schedule hS⟩, ?_⟩
  intro t ht
  obtain ⟨hn,u,hu⟩ := (show X.feasible t from ht)
  exact (Nat.cast_le.mpr (Nat.find_min' h ⟨_,floor_schedule hu⟩)).trans (Nat.floor_le hn)

end Flat

/-- Standard ratio guarantee stated only at the real optimum of a nonempty
    public instance. -/
def OptApprox (m : ℕ) (rot : Bool) (ε : ℝ) (alg : Flat m → ℝ) : Prop :=
  ∀ X, 0 < X.n → 0 < X.k → X.valid rot → X.feasible (alg X) ∧
    ∀ opt, IsLeast {t | X.feasible t} opt → alg X ≤ (m-ε)*opt

theorem ratio_iff {alg : Flat m → ℝ} (he : ε ≤ (m : ℝ)) :
    OptApprox m rot ε alg ↔ PositiveApprox m rot ε alg := by
  constructor
  · intro h X hn hk hv
    obtain ⟨f,a⟩ := h X hn hk hv
    obtain ⟨C,hC⟩ := Flat.minimum f
    exact ⟨f,fun _ hc => (a C hC).trans
      (mul_le_mul_of_nonneg_left (hC.2 hc) (sub_nonneg.mpr he))⟩
  · intro h X hn hk hv
    obtain ⟨f,a⟩ := h X hn hk hv
    exact ⟨f,fun _ ho => a _ ho.1⟩

theorem lift_opt {alg : Flat m → ℝ} (h : OptApprox m rot ε alg)
    (he : ε ≤ (m : ℝ)) : JS.Approx m rot ε (lift (withEmpty alg)) :=
  to_internal (extend_positive ((ratio_iff he).mp h) he)

end
end JS.Public

#print axioms JS.Public.route_mod
#print axioms JS.Public.common_route
#print axioms JS.Public.flatten_valid
#print axioms JS.Public.unary_eq
#print axioms JS.Public.schedule_iff
#print axioms JS.Public.to_internal
#print axioms JS.Public.lift_opt

