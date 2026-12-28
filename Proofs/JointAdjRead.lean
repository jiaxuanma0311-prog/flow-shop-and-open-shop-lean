import JointAdjacency
namespace SharpFlow.Advice.Eliminate.Wiring.Ordered
set_option maxHeartbeats 320000
set_option maxRecDepth 2800

/-- Queries at a fixed input length. Each second coordinate includes
    the cost of producing that answer. The EDGE arguments are source,
    then destination. The flag attached to a TYPE marks the output. -/
structure Access where
  size : ℕ × ℕ
  kind : ℕ → ((ℕ ⊕ Op) × Bool) × ℕ
  edge : ℕ → ℕ → Bool × ℕ

namespace Access
variable (A : Access)

def pred (i j : ℕ) := j < A.size.1 ∧ (A.edge j i).1 = true

def output (i : ℕ) := i < A.size.1 ∧ (A.kind i).1.2 = true

/-- Multiplicity is invisible in EDGE. A binary gate may therefore
    have one or two distinct predecessors. -/
def Legal :=
  (∃! i, A.output i) ∧
  ∀ i, i < A.size.1 →
    match (A.kind i).1.1 with
    | .inl _ => ∀ j, ¬A.pred i j
    | .inr op =>
      (∃ j, A.pred i j) ∧
      (∀ a b c, A.pred i a → A.pred i b → A.pred i c → a=b ∨ a=c ∨ b=c) ∧
      (op = .inv → ∀ a b, A.pred i a → A.pred i b → a=b)

def Valid := A.Legal ∧
  ∃ height : ℕ → ℕ, (∀ i, i < A.size.1 → height i < A.size.1) ∧
  ∀ i j, i < A.size.1 → j < A.size.1 → (A.edge i j).1 = true → height i < height j

/-- Truth on the original adjacency relation. This definition neither
    orders nor chooses the arguments of a gate. -/
def Solution (x : Bits) (y : Bool) :=
  ∃ v : ℕ → Bool, (∀ i, A.output i → v i = y) ∧
    ∀ i, i < A.size.1 →
      match (A.kind i).1.1 with
      | .inl j => v i = atBit x j
      | .inr .inv => ∀ j, A.pred i j → v i = !(v j)
      | .inr .both => (v i = true ↔ ∀ j, A.pred i j → v j = true)
      | .inr .either => (v i = true ↔ ∃ j, A.pred i j ∧ v j = true)

def Timed (t : ℕ) :=
  A.size.2 ≤ t ∧ (∀ i, i < A.size.1 → (A.kind i).2 ≤ t) ∧
    ∀ i j, i < A.size.1 → j < A.size.1 → (A.edge i j).2 ≤ t

def collect (ask : ℕ → Bool × ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([],1)
  | j::js =>
    let u := ask j
    let t := collect ask js
    (if u.1 then j::t.1 else t.1,u.2+5+t.2)

def incoming (m i : ℕ) := collect (fun j => A.edge j i) (List.range m)

def pair : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | [a] => (a,a)
  | a::b::_ => (a,b)

def encode : ℕ ⊕ Op → ℕ × ℕ → Node
  | .inl j, _ => .inl j
  | .inr op, ab => .inr (op,ab)

structure Row where
  gate : Node
  mark : Option ℕ
  fee : ℕ

def fetch (m i : ℕ) : Row :=
  let t := A.kind i
  let e := A.incoming m i
  ⟨encode t.1.1 (pair e.1),if t.1.2 then some i else none,t.2+8+e.2⟩

def lookup (table : Array Node) (i : ℕ) : Node := table[i]?.getD (.inl 0)

/-- Query SIZE once, TYPE once per vertex and EDGE once per ordered
    pair. Only the emitted array is retained in the gate accessor. -/
def read : DAG × ℕ :=
  let s := A.size
  let rows := (List.range s.1).map (A.fetch s.1)
  let table := (rows.map Row.gate).toArray
  let result := (rows.filterMap Row.mark).head?.getD 0
  (⟨s.1,lookup table,result⟩,s.2+12*(s.1+1)+(rows.map Row.fee).sum)

theorem size_eq : A.read.1.m = A.size.1 := rfl
theorem paid : A.read.1.m ≤ A.read.2 := by
  simp only [read]
  omega

theorem collect_eq (ask : ℕ → Bool × ℕ) (xs : List ℕ) :
    (collect ask xs).1 = xs.filter (fun j => (ask j).1) := by
  induction xs with
  | nil => rfl
  | cons j js ih => simp only [collect,List.filter_cons,ih]

theorem collect_cost (ask : ℕ → Bool × ℕ) (xs : List ℕ) (t : ℕ)
    (h : ∀ j ∈ xs, (ask j).2 ≤ t) :
    (collect ask xs).2 ≤ xs.length*(t+5)+1 := by
  induction xs with
  | nil => simp [collect]
  | cons j js ih =>
    have b := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    have hj := h j (List.mem_cons_self ..)
    rw [collect,List.length_cons,Nat.succ_mul]
    dsimp only
    omega

theorem cost {t : ℕ} (time : A.Timed t) :
    A.read.2 ≤ 64*(A.size.1+1)^2*(t+1) := by
  let m := A.size.1
  let rows := (List.range m).map (A.fetch m)
  let B := (m+1)*(t+16)
  have each : ∀ u ∈ rows.map Row.fee, u ≤ B := by
    intro u hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have b := List.mem_range.mp hi
    have e := collect_cost (fun j => A.edge j i) (List.range m) t
      (fun j hj => time.2.2 _ _ (List.mem_range.mp hj) b)
    rw [List.length_range] at e
    have a := time.2.1 i b
    dsimp only [fetch,incoming,B]
    rw [Nat.succ_mul m,Nat.mul_add]
    rw [Nat.mul_add m] at e
    omega
  have total : (rows.map Row.fee).sum ≤ m*B := by
    simpa only [rows,List.length_map,List.length_range,smul_eq_mul] using
      List.sum_le_card_nsmul (rows.map Row.fee) B each
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right time.1 (12*(m+1))) total)
  change t + 12*(m+1) + m*B ≤ 64*(m+1)^2*(t+1)
  unfold B
  nlinarith [Nat.zero_le (m^2*t),Nat.zero_le (m*t)]

end Access
end SharpFlow.Advice.Eliminate.Wiring.Ordered
