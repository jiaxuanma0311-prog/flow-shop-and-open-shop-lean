import SearchWorkLinkPhase
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work.Link
set_option maxHeartbeats 550000
set_option maxRecDepth 3200

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

variable (G : Feed) {m n : ℕ}

/-- Width and certificate length are obtained once. Keep the same
    width for the inner verifier, the outer round and the final take. -/
def choose (i : ℕ) : Paid Bits × ℕ :=
  let a := G.width i
  let b := G.cert i
  let raw := G.verifier i
  let v := raw.1.rename (Advised.limit a.1)
  let d := round G v a.1 b.1 false
  let net := d.1.circuit.neg.rename Test.switch
  let e := round G net 0 a.1 true
  let used := 3 + i + a.1 + b.1 + walk raw.1 + d.1.visits +
    negVisits d.1.circuit.size + walk d.1.circuit.neg
  (⟨(e.1.pick.getD []).take a.1,used + e.1.visits + a.1 + 2⟩,
    a.2+b.2+raw.2+d.2+e.2)

theorem choose_ok {Z q : ℕ} (h : covered G.runner G.charges Z q) :
    let i := G.runner.row q
    let t := choose G i
    let s := sample G.runner i
    t.1 = s ∧ t.2 ≤ s.visits * reserve G.charges Z := by
  intro i t s
  obtain ⟨_,base,p,r⟩ := h
  let T := G.runner.table i
  let M := reserve G.charges Z
  obtain ⟨ep,bp⟩ := round_ok G T.V T.a T.b false p
  obtain ⟨er,br⟩ := round_ok G (accept G.runner i).out 0 T.a true r
  have b := add (add (one M base (le_refl 1)) bp) br
  dsimp only [t,s,choose,sample]
  dsimp only [T,Runner.table,Feed.runner] at ep er
  rw [ep]
  dsimp only [accept,Feed.runner] at er ⊢
  rw [er]
  refine ⟨rfl,b.trans (Nat.mul_le_mul_right M ?_)⟩
  dsimp only [T,Runner.table,accept,Feed.runner]
  omega

def finish (input : Bits) (prior : ℕ) : Paid Bool × ℕ :=
  let q := input.length
  let i := G.row q
  let t := choose G i.1
  let d := G.decision q
  (⟨d.1.run (read [] (input ++ t.1.out)),
    prior + t.1.visits + t.1.out.length + walk d.1⟩,
    (i.2+d.2)+t.2)

def ideal (input : Bits) (prior : ℕ) : Paid Bool :=
  let q := input.length
  let t := sample G.runner (G.runner.row q)
  let d := G.runner.decision q
  ⟨d.run (read [] (input ++ t.out)),
    prior + t.visits + t.out.length + walk d⟩

theorem finish_ok (input : Bits) (prior : ℕ) (pos : 1 ≤ prior) {Z : ℕ}
    (h : covered G.runner G.charges Z input.length) :
    let u := finish G input prior
    let v := ideal G input prior
    u.1 = v ∧ u.2 ≤ v.visits * reserve G.charges Z := by
  obtain ⟨et,bt⟩ := choose_ok G h
  have b := add (one (reserve G.charges Z) h.1 pos) bt
  dsimp only [finish,ideal]
  change (choose G (G.row input.length).1).1 = _ at et
  rw [et]
  exact ⟨rfl,b.trans (Nat.mul_le_mul_right _ (by omega))⟩

def execute (a b c : Cl n → Literal m) : Paid Bool × ℕ :=
  let w := writeClauses a b c (List.finRange (n+1))
  let v := w.out.rename (Advised.limit 0)
  let F := encode v m
  let input := F.input [] [] (m+v.size)
  finish G input (m+n+4+w.visits+3*walk w.out+3*input.length)

theorem execute_ok (a b c : Cl n → Literal m) :
    let t := execute G a b c
    let s := Work.decide G.runner a b c
    t.1 = s ∧ t.2 ≤ s.visits * reserve G.charges s.visits := by
  let w := writeClauses a b c (List.finRange (n+1))
  let v := w.out.rename (Advised.limit 0)
  let input := (encode v m).input [] [] (m+v.size)
  have eq : input.length = cnfLength a b c := by
    dsimp only [input,v,w]
    rw [write_eq];rfl
  have h := all_calls G.runner G.charges a b c
  rw [←eq] at h
  exact finish_ok G input (m+n+4+w.visits+3*walk w.out+3*input.length) (by omega) h

/-- The bound uses reserve only in the proof. The execution adds
    generators' actual second components, not the sum of their maxima. -/
def run (a b c : Cl n → Literal m) : Bool × ℕ :=
  let t := execute G a b c
  (t.1.out,t.1.visits * cellCost t.1.visits + t.2)

theorem run_ok (a b c : Cl n → Literal m) :
    let t := run G a b c
    let s := Work.decide G.runner a b c
    t.1 = s.out ∧ t.2 ≤ invoice G.charges s.visits := by
  obtain ⟨e,b⟩ := execute_ok G a b c
  dsimp only [run,invoice]
  rw [e,Nat.mul_add]
  exact ⟨rfl,Nat.add_le_add_left b _⟩

#print axioms run_ok
end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work.Link
