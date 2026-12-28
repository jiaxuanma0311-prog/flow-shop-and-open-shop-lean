import JointAdjPass
namespace SharpFlow.Advice.Eliminate.Wiring.Ordered.DAG
set_option maxHeartbeats 450000

variable (G : DAG) (x : Bits)
def layers : ℕ → List Entry
  | 0 => []
  | r+1 => layers r ++ G.level G.m

def state (r : ℕ) := (G.layers r).foldl step (read [] x ∘ first)

theorem level_out (r : ℕ) :
    G.Front x (fun a => G.state x r (.back a)) 0 (G.state x (r+1)) := by
  induction r with
  | zero =>
    apply pass (i:=G.m) (f:=G.state x 0) le_rfl
    exact ⟨fun _ => rfl,fun a => by rw [Nat.sub_self,Nat.zero_add],fun a l h => by omega⟩
  | succ r ih =>
    rw [show G.state x (r+1+1) = (G.level G.m).foldl step (G.state x (r+1)) by
          simp only [state,layers,List.foldl_append]]
    apply pass le_rfl
    exact ⟨ih.1,fun a => by rw [Nat.sub_self,Nat.zero_add],fun a l h => by omega⟩

theorem stabilizes (v : ℕ → Bool) (val : ∀ i, i < G.m → v i = NodeEval x v (G.gate i))
    (rank : ℕ → ℕ)
    (pred : ∀ i, i < G.m → ∀ op a b, G.gate i = .inr (op,a,b) →
      a < G.m ∧ b < G.m ∧ rank a < rank i ∧ rank b < rank i)
    (r i : ℕ) (idx : i < G.m) (ready : rank i < r) :
    G.state x r (.back i) = v i := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    have h := (G.level_out x r).2.2 i (Nat.zero_le _) idx
    rw [Nat.sub_zero] at h
    rw [h,val i idx]
    cases eq : G.gate i with
    | inl j => rfl
    | inr z =>
      obtain ⟨op,a,b⟩ := z
      obtain ⟨ha,hb,ra,rb⟩ := pred i idx op a b eq
      simp only [NodeEval,ih a ha (by omega),ih b hb (by omega)]

def table : Table := ⟨G.layers G.m,.back G.out⟩

theorem table_size : G.table.rows.length = G.m * G.m := by
  suffices ∀ r, (G.layers r).length = r*G.m from this G.m
  intro r
  induction r with
  | zero => simp [layers]
  | succ r ih => rw [layers,List.length_append,length_level,ih,Nat.succ_mul]

theorem table_eval {y : Bool} (h : G.Valid) (s : G.Solution x y) : G.table.eval x = y := by
  obtain ⟨ho,rank,hr⟩ := h
  obtain ⟨v,out,ev⟩ := s
  rw [Table.eval,value_fold]
  exact (G.stabilizes x v ev rank (fun i hi => (hr i hi).2)
    G.m G.out ho (hr G.out ho).1).trans out

end SharpFlow.Advice.Eliminate.Wiring.Ordered.DAG
