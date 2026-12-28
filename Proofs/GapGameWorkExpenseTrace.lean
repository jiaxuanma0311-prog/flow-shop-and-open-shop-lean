import GapGameWorkExpenseBounds
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000

variable {M : Bundle} {u a top N : ℕ} {V : Type} [Fintype V]
    {φ : (V → Bool) → Bool} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) {D : Provider p} (Q : Tables D)

structure Entry where
  prior : ℕ
  accesses : ℕ
  answer : Paid

def limitSize (p : Parameters) (N a : ℕ) :=
  (cap N a (overhead a p.A))^(p.A+1)

noncomputable def line (s : Source M (u^8) a) (ok : p.Fits a) (large : minimum p a ≤ u)
    (old : M.game.LocalSizes (u^8) a) : Entry :=
  let E := atScale D ok large s.state.P
  let r := stream s E (Q.scale ok large s.state.P)
  ⟨(s.step H Q ok large old).charge,requests E r,pay s E r⟩

def Within (B : ℕ) (e : Entry) : Prop :=
  e.accesses ≤ 8*B^5 ∧ e.answer.cost ≤ 102*B^6 ∧
    e.answer.query.size + e.answer.proof.size = e.accesses

theorem line_bound (s : Source M (u^8) a) (ok : p.Fits a) (large : minimum p a ≤ u)
    (old : Bounded φ M.game top (u^8) a (overhead a p.A))
    (high : top ≤ N^8) (base : Fintype.card V ≤ N) (hs : u^8 ≤ top) :
    Within (limitSize p N a) (line H Q s ok large old.sizes) := by
  let E := atScale D ok large s.state.P
  let q : Physical E := Q.scale ok large s.state.P
  have up : cap N a (overhead a p.A) ≤ limitSize p N a :=
    Nat.le_self_pow (Nat.succ_ne_zero _) _
  have e := (edge_cap (M:=M) old high base).trans up
  have l : length (u^8) a ≤ cap N a (overhead a p.A) := length_cap high hs
  have m : (length (u^8) a)^p.A ≤ limitSize p N a :=
    (Nat.pow_le_pow_left l p.A).trans (Nat.pow_le_pow_right cap_pos (Nat.le_succ _))
  refine ⟨access_count s E q (available large).2.1 ok.1 e (l.trans up) m,
    cost_bound s E q (available large).2.1 ok.1 e (l.trans up) m,?_⟩
  simp only [line, pay, requests, List.size_toArray, List.length_map]

/-- This recording function refers to the actual preceding layer of
    produce at every depth. It is an instrumented description of the
    extra work, not an instruction to rerun previous layers. -/
noncomputable def record (ok : p.Fits a)
    (init : Source M top a) (old : Bounded φ M.game top top a (overhead a p.A))
    (high : top ≤ N^8) (base : Fintype.card V ≤ N)
    (n u : ℕ) (large : minimum p a ≤ u) (hs : u^(8^n) = top) :
    List Entry := by
  induction n generalizing u with
  | zero => exact []
  | succ n ih =>
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ',pow_mul] at hs
    let prev := produce H Q ok init old high base n (u^8) big hs
    exact line H Q prev.source ok large prev.chain.sizes :: ih (u^8) big hs

theorem matches_output (ok : p.Fits a)
    (init : Source M top a) (old : Bounded φ M.game top top a (overhead a p.A))
    (high : top ≤ N^8) (base : Fintype.card V ≤ N)
    (n u : ℕ) (large : minimum p a ≤ u) (hs : u^(8^n) = top) :
    let log := record H Q ok init old high base n u large hs
    log.map Entry.prior = (produce H Q ok init old high base n u large hs).bills ∧
      ∀ e ∈ log, Within (limitSize p N a) e := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at hs
    subst u
    exact ⟨rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | succ n ih =>
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    have h' : (u^8)^(8^n) = top := by rw [←pow_mul,←pow_succ',hs]
    let prev := produce H Q ok init old high base n (u^8) big h'
    let l := record H Q ok init old high base n (u^8) big h'
    let item := line H Q prev.source ok large prev.chain.sizes
    have tail := ih (u^8) big h'
    have sub : u^8 ≤ top := (Nat.le_self_pow (by positivity : (8:ℕ)^n ≠ 0) _).trans h'.le
    refine ⟨?_,?_⟩
    · change item.prior :: l.map Entry.prior = item.prior :: prev.bills
      exact congrArg (List.cons item.prior) tail.1
    · change ∀ e ∈ item :: l, Within (limitSize p N a) e
      intro e h
      rcases List.mem_cons.mp h with rfl|m
      · exact line_bound H Q prev.source ok large prev.chain high base sub
      exact tail.2 e m

#print axioms matches_output
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
