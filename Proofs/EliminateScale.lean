import EliminateMachine

namespace SharpFlow.Advice
namespace Eliminate

/-- Renaming never expands the gate list. -/
theorem lower_rename {α β : Type} (c : Net α) (f : α → β) (g : β → Port) (n : Nat) :
    (c.rename f).lower g n = c.lower (g ∘ f) n := by
  induction c generalizing β n with
  | ret => rfl
  | gate a b c ih =>
    simp only [Net.rename,Net.lower,ih,Function.comp_apply]
    have h : push (.bit n) g ∘ Option.map f = push (.bit n) (g ∘ f) := by
      funext j
      cases j <;> rfl
    rw [h]

theorem lower_size {α : Type} (c : Net α) (f : α → Port) (n M : Nat)
    (h : n + c.size ≤ 2*M) (hf : ∀ a, (f a).code.length ≤ 2*M+3) :
    (c.lower f n).code.length ≤ (c.size+1)*(3*(2*M+3)+1) := by
  induction c generalizing n with
  | ret a =>
    have := hf a
    simp only [Net.lower,Formula.code,List.length_append,unary_length,List.length_nil,
      List.flatMap_nil,Net.size,Nat.one_mul,Nat.zero_add]
    omega
  | gate a b c ih =>
    rw [Net.size] at h
    have ha := hf a
    have hb := hf b
    have hi := ih (push (.bit n) f) (n+1) (by omega) (by
      rintro (_|z)
      · simp [push,Port.code]; omega
      · exact hf z)
    simp only [Formula.code,List.length_append,unary_length] at hi
    simp only [Net.lower,Formula.code,List.length_append,unary_length,List.flatMap_cons,
      Net.size,List.length_cons]
    rw [show (Port.bit n).code.length = n+3 by simp [Port.code]]
    rw [Nat.succ_mul]
    omega

def queryLog (r : Nat) := 2*r+6

theorem max_query {size a n r : Nat} (F : Formula)
    (h : F.code.length ≤ (size+1)*(3*(2*2^r+3)+1))
    (s : size ≤ 2^r) (p : a ≤ 2^r) (m : n ≤ 2^r) :
    F.q a (n + size) 0 ≤ 2^(queryLog r) := by
  have pos : 1 ≤ 2^r := Nat.one_le_two_pow
  have sq : 2^r ≤ 2^r * 2^r := by
    simpa using Nat.mul_le_mul_left (2^r) pos
  have y := Nat.mul_le_mul (show size+1 ≤ 2*(2^r) by omega)
    (show 3*(2*2^r+3)+1 ≤ 16*2^r by omega)
  rw [Nat.mul_mul_mul_comm] at y
  unfold Formula.q queryLog
  rw [Nat.pow_add,Nat.two_mul r,Nat.pow_add]
  omega

/-- These are bounds on source programs and the total width of the
rows, as functions of a dyadic input bound. -/
structure Budget (A : Advised) (d : Nat) : Prop where
  rows : ∀ r q, q ≤ 2^r → (A.widths q).sum ≤ (r+2)^d
  gates : ∀ r q, q ≤ 2^r → Program.cost (A.decision q) ≤ 2^((r+2)*d)

def nextLog (d r : Nat) := ((queryLog r + 2)^d + (r+(queryLog r+2)*d+5)) + 1

theorem grow (d r : Nat) : r ≤ nextLog d r := by unfold nextLog; omega

theorem gate_arithmetic {a b r t u : Nat} (s : a ≤ 2^r) (m : b ≤ 2^r) :
    2^u * ((b+a)*(2^t+1) + a*13 + 3) + 1 ≤ 2^(u+(r+t+5)+1) := by
  have ps : 1 ≤ 2^r := Nat.one_le_two_pow
  have pt : 1 ≤ 2^t := Nat.one_le_two_pow
  have sq : 2^r ≤ 2^r * 2^t := by simpa using Nat.mul_le_mul_left (2^r) pt
  have y := Nat.mul_le_mul (show b+a ≤ 2*2^r by omega)
    (show 2^t+1 ≤ 2*2^t by omega)
  rw [Nat.mul_mul_mul_comm] at y
  have x : (b+a)*(2^t+1) + a*13 + 3 ≤ 2^(r+t+5) := by
    rw [Nat.pow_add,Nat.pow_add]
    omega
  have z := Nat.mul_le_mul_left (2^u) x
  rw [← Nat.pow_add] at z
  have h : 1 ≤ 2^(u+(r+t+5)) := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

theorem search_cost {A : Advised} {d r : Nat} (spec : A.Spec) (B : Budget A d)
    (c : Net Port) (a n : Nat)
    (s : c.size ≤ 2^r) (m : n ≤ 2^r)
    (q : (encode c n).q a (n+c.size) 0 ≤ 2^queryLog r) :
    (combined (encode c n).check (n+c.size)
      (A.family spec (encode c n) a (n+c.size)).plans).size + 1 ≤ 2^nextLog d r := by
  let F := encode c n
  let D := A.family spec F a (n+c.size)
  have z := D.gates (2^((queryLog r+2)*d)) (by
    intro t _ k _
    change (A.ask F a (n+c.size) t k).size ≤ _
    rw [Advised.ask_size]
    apply B.gates
    exact Nat.le_trans (Nat.sub_le _ _) (by simpa [Formula.q,F] using q))
  have y : D.widths.sum ≤ (queryLog r + 2)^d := B.rows _ _ q
  change (combined F.check (n+c.size) D.plans).size + 1 ≤ _
  have y' := Nat.pow_le_pow_right (by decide : 0 < 2) y
  apply Nat.le_trans (Nat.add_le_add_right z 1)
  dsimp [F]
  rw [encoded_size]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ y') 1)
    (gate_arithmetic s m)

theorem limit_bound {a b M : Nat} (ha : a ≤ M) (hb : b ≤ M) (p : Port) :
    ((cap b ∘ Advised.limit a) p).code.length ≤ 2*M + 3 := by
  cases p with
  | lit => simp [cap,Advised.limit,Port.code]
  | key i =>
    by_cases h : i < a <;> simp [cap,Advised.limit,h,Port.code] <;> omega
  | bit i =>
    by_cases h : i < b <;> simp [cap,Advised.limit,h,Port.code] <;> omega

theorem switch_bound {a M : Nat} (ha : a ≤ M) (p : Port) :
    ((cap a ∘ Test.switch) p).code.length ≤ 2*M + 3 := by
  cases p with
  | lit | bit => simp [cap,Test.switch,Port.code] <;> omega
  | key i =>
    by_cases h : i < a <;> simp [cap,Test.switch,h,Port.code] <;> omega

namespace Advised

variable (A : Advised) (s : A.Spec)

def firstFamily (i : Nat) : (A.table i).First :=
  let T := A.table i
  A.family s (encode T.V T.b) T.a (T.b + T.V.size)

def secondFamily (i : Nat) : (A.table i).Second (A.firstFamily s i) :=
  let T := A.table i
  let D := A.firstFamily s i
  A.family s (encode (T.accept D) T.a) 0 (T.width D)

/-- Register verifier, witness and table dimensions at a fixed row. -/
structure Small (i r : Nat) : Prop where
  tableSize : A.width i ≤ 2^r
  witnessSize : A.cert i ≤ 2^r
  validator : Program.cost (A.verifier i) ≤ 2^r

theorem first_length {i r : Nat} (h : A.Small i r) :
    (encode (A.table i).V (A.table i).b).q (A.table i).a
      ((A.table i).b + (A.table i).V.size) 0 ≤ 2^queryLog r := by
  apply max_query _ _ (by simpa [table] using h.validator) h.tableSize h.witnessSize
  simp only [encode,table,lower_rename,Net.size_rename]
  apply lower_size _ _ _ _ _ (limit_bound h.tableSize h.witnessSize)
  rw [Program.unroll_size]
  have := h.validator
  have := h.witnessSize
  omega

theorem first_cost {i r d : Nat} (B : Budget A d) (h : A.Small i r) :
    ((A.table i).accept (A.firstFamily s i)).size ≤ 2^nextLog d r := by
  rw [Test.accept,Net.size_rename,Net.size_neg]
  exact search_cost s B _ _ _ (by simpa [table] using h.validator)
    h.witnessSize (A.first_length h)

theorem second_length {i r d : Nat} (B : Budget A d) (h : A.Small i r) :
    let T := A.table i
    let D := A.firstFamily s i
    (encode (T.accept D) T.a).q 0 (T.width D) 0 ≤ 2^queryLog (nextLog d r) := by
  have y : (A.table i).a ≤ 2^nextLog d r :=
    Nat.le_trans h.tableSize (Nat.pow_le_pow_right (by decide) (grow d r))
  have z := A.first_cost s B h
  dsimp only [Test.width]
  apply max_query _ _ z (Nat.zero_le _) y
  simp only [encode,Test.accept,lower_rename,Net.size_rename]
  apply lower_size _ _ _ _ _ (switch_bound y)
  rw [Test.accept,Net.size_rename] at z
  omega

theorem second_cost {i r d : Nat} (B : Budget A d) (h : A.Small i r) :
    let T := A.table i
    let D := A.firstFamily s i
    (combined (T.target D) (T.width D) (A.secondFamily s i).plans).size + 1 ≤
      2^nextLog d (nextLog d r) := by
  have y : (A.table i).a ≤ 2^nextLog d r :=
    Nat.le_trans h.tableSize (Nat.pow_le_pow_right (by decide) (grow d r))
  exact search_cost s B _ _ _ (A.first_cost s B h) y (A.second_length s B h)

end Advised

/-- Number of NANDs in all adaptive queries in one search, including
one negation for each candidate bit. -/
def queryCharge (p : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => (p n).size + 1 + queryCharge p n

theorem try_charge {α : Type} (p : Plan) (test : Net Port)
    (k : Nat → α) (l : Bool → α) (v : List α) (n : Nat) :
    (tryPlan p test k l v n).size = queryCharge p n + test.size := by
  induction n generalizing α with
  | zero => simp [queryCharge,tryPlan]
  | succ j ih => simp [tryPlan,ih,queryCharge,Nat.add_assoc]

/-- Charge all the trials, including those after the first success. -/
def extractionCharge (test : Net Port) (n : Nat) : List Plan → Nat
  | [] => 0
  | p::ps => queryCharge p n + test.size + extractionCharge test n ps + 3

theorem extraction_gates (test : Net Port) (n : Nat) (plans : List Plan) :
    extractionCharge test n plans = (combined test n plans).size := by
  induction plans with
  | nil => rfl
  | cons p ps ih =>
    simp only [extractionCharge,combined,Net.size_disj,trial,try_charge,ih]

def Advised.totalCharge (A : Advised) (s : A.Spec) (i : Nat) : Nat :=
  let T := A.table i
  let D := A.firstFamily s i
  (T.accept D).size + extractionCharge (T.target D) (T.width D) (A.secondFamily s i).plans

theorem Advised.total_bound {A : Advised} {i r d : Nat} (s : A.Spec)
    (B : Budget A d) (h : A.Small i r) :
    A.totalCharge s i ≤ 2^(nextLog d (nextLog d r)+1) := by
  have h1 := A.first_cost s B h
  have h2 := A.second_cost s B h
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (grow d (nextLog d r))
  simp only [Advised.totalCharge,extraction_gates,Nat.pow_succ]
  dsimp only at h2
  omega

end Eliminate
end SharpFlow.Advice

