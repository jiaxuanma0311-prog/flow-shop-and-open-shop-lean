import T2.GameInput
import T2.GameSemantics
import GamePolyExec
import DecoderOrder

namespace FinalT2.GameProgram
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate UniformWork Literature
open Build GameTuple
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 12000
set_option exponentiation.threshold 5000

variable {D : Class} {m : Native D} {H : SharpFlow.Tests.Ports.Numbered.Provider}
  {p : Parameters} {E : Work.Provider p} {Q : Tables E} {a z c : ℕ}

def N (c : ℕ) (xs : List Clause) := (GameInput.word c xs).length
def t (c : ℕ) (xs : List Clause) := Prime.row (N c xs)+1

abbrev Output (H : SharpFlow.Tests.Ports.Numbered.Provider) (E : Work.Provider p)
    (a z c : ℕ) (xs : List Clause) :=
  let d := GameInput.data c xs
  Result H E d.F d.x d.v d.k (t c xs) a z

/- Bit bounds in the paper are expressed without real powers by
   taking the sixteenth power of each nonnegative integer size. -/
structure Checked (xs : List Clause) (r : Output H E a z c xs) : Prop where
  prime : (t c xs+1).Prime
  least : ∀ q, (N c xs) ≤ 2^q → Nat.Prime q → t c xs+1 ≤ q
  ceiling : ∀ w, t c xs+1 ≤ w^z → r.w ≤ w
  scale : t c xs+1 ≤ r.w^z
  edges : Fintype.card r.M.E ≤ (N c xs)^(1+8*overhead a p.A)
  left : ∀ x, (Fintype.card (Tight.Old r.M x))^16 ≤ t c xs+1
  right : ∀ y, (Fintype.card (r.M.game.Incoming y))^16 ≤ t c xs+1
  tuple : (Fintype.card (Fin ((2*r.w)^(9*a)) × Bit r.source))^16 ≤ t c xs+1
  symbol : (Fintype.card (Bit r.source))^16 ≤ t c xs+1
  description : ∀ x, records (circuit r.source r.chain.sizes x) ≤ 2^((2*r.w)^a) ∧
    (records (circuit r.source r.chain.sizes x) * (4+2*(2*r.w)^a))^16 ≤ t c xs+1
  verification : ∀ x w, (game r.source r.chain.sizes).valid x w ↔
    (circuit r.source r.chain.sizes x).run (loaded r.source x (w ∘ ix r.source x)) = true
  projects : ∀ e w, (game r.source r.chain.sizes).proj e w =
    w (ix r.source _ ⟨e,rfl⟩)
  yes : SAT xs → (game r.source r.chain.sizes).Perfect
  no : ¬ SAT xs → (game r.source r.chain.sizes).RobustSound (1/((↑(2*r.w):ℝ)^2))
  repeated_yes : SAT xs → ((game r.source r.chain.sizes).parallel (4*z)).Perfect
  repeated_no : ¬ SAT xs → ((game r.source r.chain.sizes).parallel (4*z)).RobustSound
    (1/((↑(t c xs+1):ℝ)^2))

theorem verify (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z) (xs : List Clause)
    (r : Output H E a z c xs) : Checked xs r := by
  have ha := ok.1
  have P : (t c xs+1).Prime := (GameInput.prime c xs).1
  have pos : 0 < 2*r.w := by have := r.scale;omega
  have small {i k : ℕ} (h : i ≤ (2*r.w)^k) (e : k ≤ 32*a) : i^16 ≤ t c xs+1 :=
    (Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_right pos e)) _).trans r.tiny
  have gap := r.chain.built.separates
  have yes : SAT xs → (game r.source r.chain.sizes).Perfect :=
    fun h => complete r.source r.chain.sizes (gap.1 ((GameInput.correct c xs).mpr h))
  have no : ¬ SAT xs → (game r.source r.chain.sizes).RobustSound (1/((↑(2*r.w):ℝ)^2)) :=
    fun h => sound r.source r.chain.sizes (gap.2 (mt (GameInput.correct c xs).mp h))
  refine ⟨P,?_,?_,r.enough,r.chain.le_polynomial r.ceiling (Eliminate.Compact.vars _ _ _ _),
    fun x => small (r.source.state.P.degree x) (by omega),
    fun y => small (r.chain.sizes.2 y) (by omega),
    small (label_size r.source r.scale ha) (by omega),
    small (GameTuple.bits r.source r.scale ha) (by omega),?_,
    fun x w => (checker r.source r.chain.sizes x _).symm,
    fun _ _ => rfl,yes,no,fun h => parallel_perfect _ _ (yes h),
    fun h => GameRepeat.repeated ds (by omega) P.pos r.enough
      (bundle r.source r.chain.sizes) (no h)⟩
  · intro q hq pr
    change Prime.row _ + 2 ≤ _
    rw [Prime.label]
    exact Prime.first _ _ pr (Prime.upper hq pr.pos)
  · intro w hw
    rw [r.width_eq]
    let f := fun i : ℕ => decide (t c xs+1 ≤ i^z)
    have h := search_spec f (t c xs+1)
    by_cases le : w ≤ t c xs+1
    · exact (h.2 w le (decide_eq_true hw)).2
    exact h.1.trans (by omega)
  · intro x
    have v := described r.source r.chain.sizes r.scale ha x
    exact ⟨v.1,small v.2 (by omega)⟩

/-- The dense output contains all the edges, tape cells, flags,
    alphabet codes and pin numbers used by the checker. -/
theorem build (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass))
    (ports : PortPoly.Routine m H) (dec : GamePoly.Decode.Canonical m Q)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z) (large : (minimum p a)^z ≤ c) :
    ∃ f R, m.poly f ∧ ∀ xs, ∃ r : Output H E a z c xs,
      f (formula xs) = GamePoly.Loop.frame r.source ∧
      r.bills.sum ≤ Polynomial.eval (N c xs) R ∧ Checked xs r := by
  obtain ⟨k,hk,parse⟩ := GameInput.input ops measure c
  obtain ⟨R,total_eq⟩ := Build.polynomial_total H E a
  refine ⟨_,R,m.compose hk (GamePoly.Execute.program_poly ops ports dec.routine a z),?_⟩
  intro xs
  let d := GameInput.data c xs
  have b := GameInput.prime c xs
  have l : (minimum p a)^z ≤ t c xs+1 := large.trans b.2.1
  have lo : t c xs+1 ≤ (GamePoly.Input.body d).length := b.2.2.1
  have hi : (GamePoly.Input.body d).length ≤ 2^(t c xs+1) := b.2.2.2
  let r := realize H Q d.F d.x d.v d.k ds ok hz l lo hi
  refine ⟨r,?_,r.cost.trans_eq (total_eq _),verify ds ok hz xs r⟩
  rw [parse]
  have h := GamePoly.Execute.program_ok H dec.routine ok d
    (GamePoly.ids (t c xs+1)) (GamePoly.ids_length _) ds hz l lo hi
  rw [show d.w = [] by rfl,List.append_nil] at h
  exact h

theorem lemma2 (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass))
    (ports : PortPoly.Routine m H) (dec : GamePoly.Decode.Canonical m Q)
    (ds : DS14) :
    ∃ a z c, 1 ≤ z ∧ 16*(30*a+1) < z ∧
    ∃ f R, m.poly f ∧ ∀ xs, ∃ r : Output H E a z c xs,
      f (formula xs) = GamePoly.Loop.frame r.source ∧
      r.bills.sum ≤ Polynomial.eval (N c xs) R ∧ Checked xs r := by
  obtain ⟨a,ok⟩ := p.choose
  have ha := ok.1
  exact ⟨a,1024*a,(minimum p a)^(1024*a),by omega,by omega,
    build ops measure ports dec ds ok le_rfl le_rfl⟩

#print axioms verify
#print axioms build
#print axioms lemma2
end
end FinalT2.GameProgram

