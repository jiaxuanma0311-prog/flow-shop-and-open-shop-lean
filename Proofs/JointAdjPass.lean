import JointAdjacency

namespace SharpFlow.Advice.Eliminate.Wiring.Ordered.DAG
set_option maxHeartbeats 500000

def step (f : Wire → Bool) (e : Entry) :=
  add (e.op.apply (f e.left) (f e.right)) f

theorem value_fold (w : Wire) (t : List Entry) (f : Wire → Bool) :
    value w t f = t.foldl step f w := by
  induction t generalizing f with
  | nil => rfl
  | cons e t ih => exact ih (step f e)

def atDepth (d : ℕ) : Node → Entry
  | .inl j => ⟨.both,.input j,.input j⟩
  | .inr (op,a,b) => ⟨op,.back (d+a),.back (d+b)⟩

variable (G : DAG) (x : Bits) (v : ℕ → Bool)

/-- Output the rows from high to low vertex number, so the next level
finds vertex i at backward index i. No ordering of the graph is needed. -/
def level : ℕ → List Entry
  | 0 => []
  | i+1 => atDepth (G.m-(i+1)) (G.gate i) :: level i

theorem length_level (r : ℕ) : (G.level r).length = r := by
  induction r with
  | zero => rfl
  | succ i ih => rw [level,List.length_cons,ih]

def Front (i : ℕ) (f : Wire → Bool) :=
  (∀ j, f (.input j) = atBit x j) ∧
  (∀ a, f (.back (G.m-i+a)) = v a) ∧
  (∀ a, i ≤ a → a < G.m → f (.back (a-i)) = NodeEval x v (G.gate a))

variable {G x v} {i : ℕ} {f : Wire → Bool}

theorem advance (n : Node) (h : Front G x v i f) :
    step f (atDepth (G.m-i) n) (.back 0) = NodeEval x v n := by
  rcases n with j | ⟨op,a,b⟩
  · simp [step,atDepth,add,Op.apply,h.1,NodeEval]
  · simp [step,atDepth,add,h.2.1,NodeEval]

theorem front_step (lt : i < G.m) (h : G.Front x v (i+1) f) :
    G.Front x v i (step f (atDepth (G.m-(i+1)) (G.gate i))) := by
  refine ⟨fun j => h.1 j,fun a => ?_,fun a lo hi => ?_⟩
  · rw [show G.m-i+a = G.m-(i+1)+a+1 by omega]
    exact h.2.1 a
  by_cases eq : a = i
  · subst a
    rw [Nat.sub_self]
    exact advance _ h
  rw [show a-i = a-(i+1)+1 by omega]
  exact h.2.2 a (by omega) hi

theorem pass (le : i ≤ G.m) (h : G.Front x v i f) :
    G.Front x v 0 ((G.level i).foldl step f) := by
  induction i generalizing f with
  | zero => exact h
  | succ i ih =>
    rw [level,List.foldl_cons]
    exact ih (by omega) (front_step le h)

end SharpFlow.Advice.Eliminate.Wiring.Ordered.DAG
