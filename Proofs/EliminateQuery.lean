import EliminateNet

namespace SharpFlow.Advice
namespace Eliminate

/-- One circuit for each possible number of unassigned variables.  Its
first inputs are the table bits of the formula being searched, not the
advice used for the hypothetical decision algorithm. -/
abbrev Plan := Nat → Net Port

def query (p : Plan) (x v : Bits) (n : Nat) := (p n).run (read x v)

def wire {α : Type} (k : Nat → α) (l : Bool → α) (v : List α) : Port → α
  | .lit b => l b
  | .key i => k i
  | .bit i => v[i]?.getD (l false)

theorem wire_eval {α : Type} (k : Nat → α) (l : Bool → α) (v : List α)
    (f : α → Bool) (x : Bits) (hk : ∀ i, f (k i) = atBit x i)
    (hl : ∀ b, f (l b) = b) :
    f ∘ wire k l v = read x (v.map f) := by
  funext a
  cases a with
  | lit b => exact hl b
  | key i => exact hk i
  | bit i =>
    simp only [Function.comp_apply,wire,read,atBit,List.getElem?_map]
    cases v[i]? <;> simp [hl]

/-- At each node ask whether the prefix ending in zero extends,
then share the opposite of this answer with the remaining gates. -/
def tryPlan {α : Type} (p : Plan) (test : Net Port)
    (k : Nat → α) (l : Bool → α) (v : List α) (n : Nat) : Net α :=
  match n with
  | 0 => test.rename (wire k l v)
  | j+1 =>
    let q := (p j).rename (wire k l (v ++ [l false]))
    q.neg.bind (tryPlan p test (some ∘ k) (some ∘ l) (v.map some ++ [none]) j)

theorem try_eval {α : Type} (p : Plan) (test : Net Port)
    (k : Nat → α) (l : Bool → α) (v : List α) (n : Nat)
    (x : Bits) (f : α → Bool)
    (hk : ∀ i, f (k i) = atBit x i) (hl : ∀ b, f (l b) = b) :
    (tryPlan p test k l v n).run f =
      test.run (read x (recover (query p x) (v.map f) n)) := by
  induction n generalizing α with
  | zero => simp only [tryPlan,Net.run_rename,wire_eval k l v f x hk hl,recover]
  | succ j ih =>
    simp only [tryPlan,Net.run_bind,Net.neg_eval,Net.run_rename,
      wire_eval k l _ f x hk hl,List.map_append,List.map_cons,List.map_nil,hl]
    let b := !(query p x (v.map f ++ [false]) j)
    change (tryPlan p test _ _ _ j).run (push b f) = _
    rw [ih (some ∘ k) (some ∘ l) (v.map some ++ [none]) (push b f) hk hl]
    have e : (push b f ∘ some) = f := rfl
    simp only [List.map_append,List.map_map,e,List.map_cons,List.map_nil]
    change test.run (read x (recover (query p x) (v.map f ++ [b]) j)) = _
    conv => rhs; rw [recover]
    unfold b
    cases query p x (v.map f ++ [false]) j <;> rfl

def trial (p : Plan) (test : Net Port) (n : Nat) :=
  tryPlan p test Port.key Port.lit [] n

theorem trial_eval (p : Plan) (test : Net Port) (n : Nat) (x : Bits) :
    (trial p test n).run (read x []) =
      test.run (read x (recover (query p x) [] n)) :=
  try_eval p test _ _ [] n x (read x []) (fun _ => rfl) (fun _ => rfl)

/-- The bit computed by every trial is checked on the recovered witness.
No consistency is required for the other tuples. -/
def combined (test : Net Port) (n : Nat) : List Plan → Net Port
  | [] => .ret (.lit false)
  | p::ps => (trial p test n).disj (combined test n ps)

theorem combined_eval (test : Net Port) (n : Nat) (ps : List Plan) (x : Bits) :
    (combined test n ps).run (read x []) =
      search (fun v => test.run (read x v)) n (ps.map (fun p => query p x)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [combined,Net.disj_eval,trial_eval,ih]
    rfl

def Accurate (test : Net Port) (n : Nat) (ps : List Plan) (x : Bits) :=
  ∃ p ∈ ps, ∀ v k, v.length + k = n →
    (query p x v k = true ↔ extension (fun w => test.run (read x w)) v k)

theorem combined_correct (test : Net Port) (n : Nat) (ps : List Plan) (x : Bits)
    (good : Accurate test n ps x) :
    (combined test n ps).run (read x []) = true ↔
      ∃ w : Bits, w.length = n ∧ test.run (read x w) = true := by
  rw [combined_eval]
  apply search_correct
  obtain ⟨p,hp,h⟩ := good
  exact ⟨query p x,List.mem_map.mpr ⟨p,hp,rfl⟩,h⟩

theorem trial_size_aux {α : Type} (p : Plan) (test : Net Port)
    (k : Nat → α) (l : Bool → α) (v : List α) (n d : Nat)
    (bounded : ∀ j, j < n → (p j).size ≤ d) :
    (tryPlan p test k l v n).size ≤ n * (d+1) + test.size := by
  induction n generalizing α with
  | zero => simp [tryPlan]
  | succ j ih =>
    simp only [tryPlan,Net.size_bind,Net.size_neg,Net.size_rename,Nat.succ_mul]
    have h := ih (some ∘ k) (some ∘ l) (v.map some ++ [none]) (fun i hi =>
      bounded i (by omega))
    have := bounded j (by omega)
    omega

theorem combined_size (test : Net Port) (n : Nat) (ps : List Plan) (d : Nat)
    (bounded : ∀ p ∈ ps, ∀ j, j < n → (p j).size ≤ d) :
    (combined test n ps).size ≤ ps.length * (n * (d+1) + test.size + 3) := by
  induction ps with
  | nil => simp [combined,Net.size]
  | cons p ps ih =>
    have h := ih (fun p hp => bounded p (List.mem_cons_of_mem _ hp))
    have h' := trial_size_aux p test Port.key Port.lit [] n d
      (bounded p (List.mem_cons_self))
    rw [combined,Net.size_disj,List.length_cons,Nat.succ_mul,trial]
    omega

/-- Enumerate the tuples, allowing the table lengths to vary. -/
def allBits : Nat → List Bits
  | 0 => [[]]
  | j+1 => (allBits j).map (false :: ·) ++ (allBits j).map (true :: ·)

theorem allBits_length (n : Nat) : (allBits n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allBits,ih,Nat.pow_succ,Nat.mul_two]

theorem allBits_mem {n : Nat} (w : Bits) : w ∈ allBits n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allBits]
  | succ n ih =>
    cases w with
    | nil => simp [allBits]
    | cons b w => cases b <;> simp [allBits,ih]

def tuples : List Nat → List (List Bits)
  | [] => [[]]
  | n::ns => (allBits n).flatMap (fun w => (tuples ns).map (w :: ·))

theorem fmap_length {α β : Type} (s : List α) (f : α → List β) (k : Nat)
    (h : ∀ a, (f a).length = k) :
    (s.flatMap f).length = s.length * k := by
  induction s with
  | nil => simp
  | cons a s ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]

theorem tuples_length (ns : List Nat) : (tuples ns).length = 2^ns.sum := by
  induction ns with
  | nil => rfl
  | cons a s ih =>
    rw [tuples, fmap_length _ _ (2^s.sum) (by intro b; simp [ih]),
      allBits_length,List.sum_cons,Nat.pow_add]

theorem tuple_exists (ns : List Nat) (good : Nat → Bits → Prop)
    (h : ∀ i, i < ns.length → ∃ w, w ∈ allBits (ns[i]?.getD 0) ∧ good i w) :
    ∃ t ∈ tuples ns, ∀ i, i < ns.length → good i (t[i]?.getD []) := by
  induction ns generalizing good with
  | nil => exact ⟨[], by simp [tuples], by simp⟩
  | cons a ns ih =>
    obtain ⟨w,hw,gw⟩ := h 0 (by simp)
    obtain ⟨t,ht,gt⟩ := ih (fun i => good (i+1)) (by
      intro i hi
      simpa using h (i+1) (by simpa using hi))
    refine ⟨w::t, List.mem_flatMap.mpr ⟨w,hw,List.mem_map.mpr ⟨t,ht,rfl⟩⟩,?_⟩
    rintro (_|i) hi
    · exact gw
    · exact gt _ (by simpa using hi)

/-- Row i indexes a prime, not a branch of the search.  The prime used
for a particular query is permitted to depend on the query itself. -/
structure Family (test : Net Port) (n keys : Nat) where
  widths : List Nat
  good : Nat → Bits → Prop
  plan : List Bits → Plan
  row : Bits → Bits → Nat → Nat
  existsRow : ∀ i, i < widths.length → ∃ w, w.length = widths[i]?.getD 0 ∧ good i w
  inRange : ∀ x v k, x.length = keys → v.length + k = n → row x v k < widths.length
  decides : ∀ t ∈ tuples widths, ∀ x v k, x.length = keys → v.length + k = n →
    good (row x v k) (t[row x v k]?.getD []) →
    (query (plan t) x v k = true ↔ extension (fun w => test.run (read x w)) v k)

namespace Family
variable {test : Net Port} {n keys : Nat}

def plans (D : Family test n keys) := (tuples D.widths).map D.plan

theorem count (D : Family test n keys) : D.plans.length = 2^D.widths.sum := by
  simp [plans,tuples_length]

theorem good_plan (D : Family test n keys) :
    ∃ p ∈ D.plans, ∀ x, x.length = keys → ∀ v k, v.length + k = n →
      (query p x v k = true ↔ extension (fun w => test.run (read x w)) v k) := by
  obtain ⟨t,ht,h⟩ := tuple_exists D.widths D.good (by
    intro i hi
    simpa only [allBits_mem] using D.existsRow i hi)
  refine ⟨D.plan t,List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
  exact fun x hx v k hv => D.decides t ht x v k hx hv (h _ (D.inRange x v k hx hv))

theorem accurate (D : Family test n keys) (x : Bits) (hx : x.length = keys) :
    Accurate test n D.plans x := by
  obtain ⟨p,hp,h⟩ := D.good_plan
  exact ⟨p,hp,h x hx⟩

theorem gates (D : Family test n keys) (d : Nat)
    (bound : ∀ t ∈ tuples D.widths, ∀ j, j < n → (D.plan t j).size ≤ d) :
    (combined test n D.plans).size ≤ 2^D.widths.sum * (n * (d+1) + test.size + 3) := by
  rw [← D.count]
  apply combined_size
  intro p hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  exact bound t ht

end Family

end Eliminate
end SharpFlow.Advice

