import SearchWorkComplete
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work.Link
set_option maxHeartbeats 550000
set_option maxRecDepth 3200

/-- Each invocation returns its output together with the generator work
    including the emission of the output. The counters below add that
    second component at the exact points at which the first is used. -/
structure Feed where
  row : ℕ → ℕ × ℕ
  slots : ℕ → ℕ × ℕ
  fits : ∀ m q, q ≤ m → (row q).1 < (slots m).1
  width : ℕ → ℕ × ℕ
  cert : ℕ → ℕ × ℕ
  verifier : ℕ → Net Port × ℕ
  decision : ℕ → Net Port × ℕ

def Feed.runner (G : Feed) : Runner :=
  ⟨fun q => (G.row q).1,fun q => (G.slots q).1,G.fits,fun i => (G.width i).1,
    fun i => (G.cert i).1,fun i => (G.verifier i).1,fun q => (G.decision q).1⟩

def Feed.charges (G : Feed) : Rates :=
  ⟨fun q => (G.row q).2,fun q => (G.slots q).2,fun i => (G.width i).2,
    fun i => (G.cert i).2,fun i => (G.verifier i).2,fun q => (G.decision q).2⟩

abbrev Job := ℕ → Net Port × ℕ
def strip (p : Job) : Plan := fun k => (p k).1
def within (M : ℕ) (p : Job) := ∀ k, (p k).2 ≤ M

/-- The local visits count is the one of SearchWorkTrials. The last
    coordinate counts generator work separately, including calls made
    for plans that will eventually fail. -/
def unroll {α : Type} (p : Job) (test : Net Port)
    (k : ℕ → α) (l : Bool → α) (v : List α) (n : ℕ) : Paid (Net α) × ℕ :=
  match n with
  | 0 => (⟨test.rename (wire k l v),1 + walk test⟩,0)
  | j+1 =>
    let a := p j
    let q := a.1.rename (wire k l (v ++ [l false]))
    let d := unroll p test (some ∘ k) (some ∘ l) (v.map some ++ [none]) j
    (⟨q.neg.bind d.1.out,d.1.visits + (3 + 2*walk a.1 + negVisits q.size +
      (q.neg.size+1)*(d.1.out.size+2))⟩,d.2+a.2)

theorem add {v x m u y : ℕ} (h : x ≤ v*m) (b : y ≤ u*m) :
    x+y ≤ (v+u)*m := by rw [Nat.add_mul];exact Nat.add_le_add h b

theorem one {x y : ℕ} (m : ℕ) (h : x ≤ m) (pos : 1 ≤ y) : x ≤ y*m :=
  h.trans (Nat.le_mul_of_pos_left _ pos)

variable {M : ℕ}
theorem unroll_ok {α : Type} {p : Job} (h : within M p) (test : Net Port)
    (k : ℕ → α) (l : Bool → α) (v : List α) (n : ℕ) :
    let u := unroll p test k l v n
    let w := attempt (strip p) test k l v n
    u.1 = w ∧ u.2 ≤ w.visits*M := by
  induction n generalizing α with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨eq,paid⟩ := ih (some ∘ k) (some ∘ l) (v.map some ++ [none])
    dsimp only [unroll,attempt]
    rw [eq]
    exact ⟨rfl,add paid (one M (h j) (by omega))⟩

def generate (test : Net Port) (n : ℕ) : List Job → Paid (Net Port) × ℕ
  | [] => (⟨.ret (.lit false),1⟩,0)
  | p::ps =>
    let x := unroll p test Port.key Port.lit [] n
    let y := generate test n ps
    (⟨x.1.out.disj y.1.out,y.1.visits + (x.1.visits + orVisits x.1.out.size y.1.out.size + 1)⟩,
      y.2+x.2)

theorem generate_ok (test : Net Port) (n : ℕ) (ps : List Job) (h : ∀ p ∈ ps, within M p) :
    let u := generate test n ps
    let w := build test n (ps.map strip)
    u.1 = w ∧ u.2 ≤ w.visits*M := by
  induction ps with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨e,c⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨f,d⟩ := unroll_ok (h p (List.mem_cons_self ..)) test Port.key Port.lit [] n
    dsimp only [generate,List.map_cons,build]
    rw [e,f]
    exact ⟨rfl,add c (d.trans (Nat.mul_le_mul_right _ (by omega)))⟩

def recoverBits (p : Job) (v : Bits) (n : ℕ) : Paid Bits × ℕ :=
  match n with
  | 0 => (⟨v,1⟩,0)
  | j+1 =>
    let a := p j
    let b := a.1.run (read [] (v ++ [false]))
    let d := recoverBits p (v ++ [!b]) j
    (⟨d.1.out,d.1.visits + (3+2*walk a.1)⟩,d.2+a.2)

theorem recover_ok {p : Job} (h : within M p) (v : Bits) (n : ℕ) :
    let u := recoverBits p v n
    let w := replay (strip p) v n
    u.1 = w ∧ u.2 ≤ w.visits*M := by
  induction n generalizing v with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨eq,paid⟩ := ih (v ++ [!((p j).1.run (read [] (v ++ [false])))])
    dsimp only [recoverBits,replay]
    rw [eq]
    exact ⟨rfl,add paid (one M (h j) (by omega))⟩

/-- A second invocation per prefix in the extraction round. -/
def find (test : Net Port) (n : ℕ) : List Job → Paid (Option Bits) × ℕ
  | [] => (⟨none,1⟩,0)
  | p::ps =>
    let x := recoverBits p [] n
    let y := find test n ps
    (⟨if test.run (read [] x.1.out) then some x.1.out else y.1.out,
      y.1.visits + (x.1.visits + walk test + 1)⟩,y.2+x.2)

theorem find_ok (test : Net Port) (n : ℕ) (ps : List Job) (h : ∀ p ∈ ps, within M p) :
    let u := find test n ps
    let w := extract test n (ps.map strip)
    u.1 = w ∧ u.2 ≤ w.visits*M := by
  induction ps with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨e,c⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    obtain ⟨f,d⟩ := recover_ok (h p (List.mem_cons_self ..)) [] n
    dsimp only [find,List.map_cons,extract]
    rw [e,f]
    exact ⟨rfl,add c (d.trans (Nat.mul_le_mul_right _ (by omega)))⟩

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work.Link
