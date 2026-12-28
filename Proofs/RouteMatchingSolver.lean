import RouteMatchingSolverPrice
namespace SharpFlow.Tests.Ports.Numbered.Quote
open FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 2400

open FlowShop.Game FlowShop.Game.Projection MatrixWork

section
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
  [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
  [Fintype Ω] [Nonempty Ω] (s : Source G B Ω)
  {R : Solver} {A : Algorithm} {e q c : ℕ}

theorem loaded :
    Shape s.choices.count s.count s.matrix ∧
    Eliminate.Restricted (read s.matrix) s.choices.count s.count := by
  have rows : s.matrix = pack s.choices.count s.count s.route.matrix := s.matrix_spec
  rw [rows]
  refine ⟨pack_shape _ _ _,(cells _ _ _).symm.restricted ?_⟩
  exact fun i hi => ⟨(s.route.restricted i hi).1,fun j _ => (s.route.restricted i hi).2 j⟩

theorem agrees (matchTime : Matches R A) (d : ℕ) :
    (run R d (t+1) s.count s.matrix).1 =
      s.data.query s.describes.valid 1 d (canonical A) := by
  have rows : s.matrix = pack s.choices.count s.count s.route.matrix := s.matrix_spec
  rw [Indexed.query,s.describes.agree,s.grid,s.choices.roster_length,rows]
  exact compare matchTime _ s.two s.route.n_le
    (fun i hi => ⟨(s.route.restricted i hi).1,fun j _ => (s.route.restricted i hi).2 j⟩)

theorem bound (time : Timed R c) (d : ℕ)
    (jobs : s.count ≤ 2^(e*(t+1))) (prime : t+1 = Prime.row q+2) :
    (run R d (t+1) s.count s.matrix).2 ≤ (q+2)^exponent e c := by
  have ok := loaded s
  exact price time ok.1 s.two s.route.n_le s.level_le (fun i j hi hj =>
    ((ok.2 i hi).2 j hj).2) (s.choices.machine_bound jobs) prime
end

section
variable {t a b h z k q c : ℕ} [Fact (t+1).Prime] {F : Eliminate.Formula} {x v : Bits}
  (g : Compact F x v k t b h z) (p₀ : g.M.game.Ports g.D)
  (legal : ∀ x, ∃ y, g.M.game.valid x y)
  {Ω : Type} [Fintype Ω] [Nonempty Ω]
  [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
  [DecidableEq (Fin (4*z) → g.M.Y)]
  (s : Source g.game (g.enc p₀ legal) Ω)
  {R : Solver} {A : Algorithm} {j : Scale} {cutoff L d : ℕ}

/-- Applies even to candidates that pass only the range and increasing
    path check. No entropy or expansion bound is used. -/
theorem safe (matchTime : Matches R A) (time : Timed R c) (d : ℕ)
    (seed : Fintype.card Ω ≤ 2^(a*(t+1))) (prime : t+1 = Prime.row q+2) :
    let e := Compact.exponent h z a
    let out := run R d (t+1) s.count s.matrix
    out.1 = s.data.query s.describes.valid 1 d (canonical A) ∧
    out.2 ≤ (q+2)^exponent e c ∧
    s.choices.count ≤ (q+2)^(4*(e+4)) ∧
    s.fee + out.2 ≤ (q+2)^(4*(30+15*(e+4))) + (q+2)^exponent e c := by
  intro e out
  have jobs : s.count ≤ 2^(e*(t+1)) :=
    s.size.le.trans (g.count p₀ legal seed (Fintype.card_fin _) (Fintype.card_fin _))
  have work := bound s time d jobs prime
  exact ⟨agrees s matchTime d,work,from_prime prime (s.choices.machine_bound jobs),
    Nat.add_le_add (s.polynomial jobs prime) work⟩

/-- Correctness uses the path bound. The return value on the left
    is the integer comparison made on the actual finite array. -/
theorem answer (matchTime : Matches R A)
    (seed : Fintype.card Ω ≤ 2^(a*(t+1))) (si : Spectral s.inner)
    (so : ∀ y, Spectral (s.outer y))
    (big : 512 ≤ t+1) (large : L ≤ t+1) (hd : 1 ≤ d)
    (paths : ∀ e, e < t+1 → Window.PathBound (s.paths.path e) 1 d s.paths.size (t+1))
    (quality : Guarantees A j L 1 (denominator h z a d)) :
    Reply cutoff F x v k (run R d (t+1) s.count s.matrix).1 := by
  rw [agrees s matchTime]
  exact (generated (cutoff:=cutoff) g p₀ legal s seed si so big large
    (by decide) hd paths (lift quality)).1
end

end SharpFlow.Tests.Ports.Numbered.Quote

#print axioms SharpFlow.Tests.Ports.Numbered.Quote.safe
#print axioms SharpFlow.Tests.Ports.Numbered.Quote.answer

