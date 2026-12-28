import SearchWorkLoops
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- A turn includes the row call, the decision call and forming the pins.
    Price the two renamings separately: from the length circuit to the
    pins, and from those pins to the live prefix wires. -/
def attempt {α : Type} (p : Plan) (test : Net Port)
    (k : ℕ → α) (l : Bool → α) (v : List α) (n : ℕ) : Paid (Net α) :=
  match n with
  | 0 => ⟨test.rename (wire k l v),1 + walk test⟩
  | j+1 =>
    let a := p j
    let q := a.rename (wire k l (v ++ [l false]))
    let d := attempt p test (some ∘ k) (some ∘ l) (v.map some ++ [none]) j
    ⟨q.neg.bind d.out,d.visits + (3 + 2*walk a + negVisits q.size +
      (q.neg.size+1)*(d.out.size+2))⟩

theorem attempt_out {α : Type} (p : Plan) (test : Net Port)
    (k : ℕ → α) (l : Bool → α) (v : List α) (n : ℕ) :
    (attempt p test k l v n).out = tryPlan p test k l v n := by
  induction n generalizing α with
  | zero => rfl
  | succ j ih => simp only [attempt,tryPlan,ih]

def build (test : Net Port) (n : ℕ) : List Plan → Paid (Net Port)
  | [] => ⟨.ret (.lit false),1⟩
  | p::ps =>
    let x := attempt p test Port.key Port.lit [] n
    let y := build test n ps
    ⟨x.out.disj y.out,y.visits + (x.visits + orVisits x.out.size y.out.size + 1)⟩

theorem build_out (test : Net Port) (n : ℕ) (ps : List Plan) :
    (build test n ps).out = combined test n ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [build,attempt_out,ih,combined,trial]

/-- In the outer search the output bits are needed too. Produce them
    explicitly by the same prefix trials, evaluating one circuit per step. -/
def replay (p : Plan) (v : Bits) (n : ℕ) : Paid Bits :=
  match n with
  | 0 => ⟨v,1⟩
  | j+1 =>
    let a := p j
    let b := a.run (read [] (v ++ [false]))
    let d := replay p (v ++ [!b]) j
    ⟨d.out,d.visits+(3 + 2*walk a)⟩

theorem replay_out (p : Plan) (v : Bits) (n : ℕ) :
    (replay p v n).out = recover (query p []) v n := by
  induction n generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [replay,recover]
    simp only [ih,query]
    split
    next h => rw [h]; rfl
    next h => rw [Bool.eq_false_iff.mpr h]; rfl

/-- Keep the first verified candidate in tuple order. Run every trial. -/
def extract (test : Net Port) (n : ℕ) : List Plan → Paid (Option Bits)
  | [] => ⟨none,1⟩
  | p::ps =>
    let x := replay p [] n
    let y := extract test n ps
    ⟨if test.run (read [] x.out) then some x.out else y.out,
      y.visits + (x.visits + walk test + 1)⟩

theorem extract_out (test : Net Port) (n : ℕ) (ps : List Plan) :
    (extract test n ps).out =
      (ps.map (fun p => recover (query p []) [] n)).find? (fun w => test.run (read [] w)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [extract,replay_out,ih,List.map_cons,List.find?_cons]
    split
    next h => rw [h]
    next h => rw [Bool.eq_false_iff.mpr h]

/-- Each block allows a splice and the smaller passes through the nets. -/
def block (g : ℕ) := 20*(g+4) + (g+4)*(g+4)

theorem one_block (g : ℕ) : 1 ≤ block g := by unfold block; omega

theorem or_block {x y g : ℕ} (a : x ≤ g) (b : y ≤ g) :
    orVisits x y + 1 ≤ block g := by
  have := Nat.mul_le_mul (show x+1+1 ≤ g+4 by omega) (show y+1+1+2 ≤ g+4 by omega)
  unfold orVisits joinVisits negVisits block
  omega

theorem attempt_visits {α : Type} (p : Plan) (test : Net Port)
    (k : ℕ → α) (l : Bool → α) (v : List α) (n g : ℕ)
    (h : queryCharge p n + test.size ≤ g) :
    (attempt p test k l v n).visits ≤ (n+1)*block g := by
  induction n generalizing α with
  | zero =>
    simp only [attempt,walk_eq,zero_add,one_mul]
    unfold block
    omega
  | succ j ih =>
    rw [queryCharge] at h
    have u := ih (some ∘ k) (some ∘ l) (v.map some ++ [none]) (by omega)
    have := Nat.mul_le_mul (show (p j).size+1+1 ≤ g+4 by omega)
      (show queryCharge p j + test.size + 2 ≤ g+4 by omega)
    simp only [attempt,attempt_out,try_charge,negVisits,Net.size_neg,Net.size_rename,walk_eq]
    rw [Nat.succ_mul (j+1)]
    unfold block at *
    omega

theorem replay_visits (p : Plan) (v : Bits) (n g : ℕ)
    (h : queryCharge p n ≤ g) :
    (replay p v n).visits ≤ (n+1)*block g := by
  induction n generalizing v with
  | zero => simpa only [replay,zero_add,one_mul] using one_block g
  | succ j ih =>
    rw [queryCharge] at h
    have u := ih (v ++ [!(p j).run (read [] (v ++ [false]))]) (by omega)
    rw [replay,Nat.succ_mul (j+1)]
    simp only [walk_eq]
    unfold block at *
    omega

/-- Bound both constructions, even charging the full circuit as well as
    the trace giving the successful prefix. No sharing across tuples. -/
theorem scans (test : Net Port) (n : ℕ) (ps : List Plan) (g : ℕ)
    (h : extractionCharge test n ps ≤ g) :
    (build test n ps).visits ≤ 1 + ps.length*((n+1)*block g + block g) ∧
    (extract test n ps).visits ≤ 1 + ps.length*((n+1)*block g + block g) := by
  induction ps with
  | nil => simp [build,extract]
  | cons p ps ih =>
    rw [extractionCharge] at h
    have hh := ih (by omega)
    have a := attempt_visits p test Port.key Port.lit [] n g (by omega)
    have b := replay_visits p [] n g (by omega)
    have c := or_block (g:=g) (x:=queryCharge p n + test.size)
      (y:=extractionCharge test n ps) (by omega) (by omega)
    have d : test.size + 1 + 1 ≤ block g := by unfold block; omega
    simp only [build,extract,build_out,attempt_out,try_charge,← extraction_gates,walk_eq,
      List.length_cons,Nat.succ_mul (ps.length)]
    constructor <;> omega

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

