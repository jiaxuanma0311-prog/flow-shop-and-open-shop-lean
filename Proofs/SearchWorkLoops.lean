import JointSearchCost
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- A visit is one list iteration, circuit node inspection, or requested
    source computation. Later charges expand visits into elementary work. -/
structure Paid (α : Type u) where
  out : α
  visits : ℕ

/-- Build the predecessor list once. Each map and append is a scan. -/
def strings : ℕ → Paid (List Bits)
  | 0 => ⟨[[]],1⟩
  | n+1 =>
    let z := strings n
    ⟨z.out.map (false :: ·) ++ z.out.map (true :: ·),z.visits+3*z.out.length+1⟩

theorem strings_out (n : ℕ) : (strings n).out = allBits n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [strings,ih,allBits]

theorem strings_visits (n : ℕ) : (strings n).visits ≤ 4 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := Nat.one_le_two_pow (n:=n)
    simp only [strings,strings_out,allBits_length,pow_succ]
    omega

/-- Compute the tail product once and prefix every element with every
    string at the head width. Charge for concatenating the result too. -/
def cart : List ℕ → Paid (List (List Bits))
  | [] => ⟨[[]],1⟩
  | n::ns =>
    let head := strings n
    let tail := cart ns
    ⟨head.out.flatMap (fun w => tail.out.map (w :: ·)),
      head.visits + tail.visits + head.out.length * (2*tail.out.length+1) + 1⟩

theorem cart_out (ns : List ℕ) : (cart ns).out = tuples ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [tuples,cart,strings_out,ih]

theorem cart_visits (ns : List ℕ) :
    (cart ns).visits ≤ (ns.length + 1) * (8 * 2^ns.sum) := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    have h := strings_visits n
    have a : 2^n ≤ 2^n * 2^ns.sum := by
      simpa using Nat.mul_le_mul_left (2^n) (Nat.one_le_two_pow (n:=ns.sum))
    have b : 2^ns.sum ≤ 2^n * 2^ns.sum := by
      simpa using Nat.mul_le_mul_right (2^ns.sum) (Nat.one_le_two_pow (n:=n))
    have c := Nat.mul_le_mul_left (ns.length+1) (Nat.mul_le_mul_left 8 b)
    have d := Nat.one_le_two_pow (n:=n)
    simp only [cart,cart_out,strings_out,allBits_length,tuples_length,
      List.length_cons,List.sum_cons,pow_add]
    rw [Nat.succ_mul (ns.length + 1),Nat.mul_add (2^n),Nat.mul_left_comm (2^n) 2,Nat.mul_one]
    omega

theorem tuple_shape {ns : List ℕ} {t : List Bits} (mem : t ∈ tuples ns) :
    t.map List.length = ns := by
  induction ns generalizing t with
  | nil => simp [tuples] at mem; simp [mem]
  | cons n ns ih =>
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    rw [List.map_cons,allBits_mem w |>.mp hw,ih hv]

theorem tuple_width {ns : List ℕ} {t : List Bits} (mem : t ∈ tuples ns) (j : ℕ) :
    (t[j]?.getD []).length ≤ ns.sum := by
  cases e : t[j]? with
  | none => exact Nat.zero_le _
  | some w =>
    rw [← tuple_shape mem]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨w,List.mem_of_getElem? e,rfl⟩)

/-- Count visits to the actual polymorphic gate list. The same traversal
    covers renaming, reading a valuation, and emitting gate equations. -/
def walk : {α : Type} → Net α → ℕ
  | _, .ret _ => 1
  | _, .gate _ _ d => 1 + walk d

theorem walk_eq {α : Type} (g : Net α) : walk g = g.size+1 := by
  induction g with
  | ret => rfl
  | gate a b g ih => rw [walk,Net.size,ih]; omega

/-- Binding traverses the left operand once. At every level, including
    the output, the whole continuation is renamed. -/
def splice : {α : Type} → Net α → Net (Option α) → ℕ
  | _, .ret _, d => 1 + walk d
  | _, .gate _ _ g, d =>
    1 + walk d + splice g (d.rename (Option.map some))

theorem splice_eq {α : Type} (g : Net α) (d : Net (Option α)) :
    splice g d = (g.size+1)*(d.size+2) := by
  induction g with
  | ret => simp [splice,walk_eq,Net.size]; omega
  | gate a b g ih =>
    rw [splice,walk_eq,ih,Net.size_rename,Net.size,Nat.succ_mul (g.size+1)]
    omega

/-- Each formula below unfolds the defining binds. They charge every
    rename including those hidden in bind, with shared inputs. -/
def negVisits (x : ℕ) := (x+1)*3
def joinVisits (x y : ℕ) := y+1+(y+1)*3+(x+1)*(y+1+2)
def orVisits (x y : ℕ) := negVisits x + negVisits y + joinVisits (x+1) (y+1)
def andVisits (x y : ℕ) := joinVisits x y + negVisits (x+y+1)

theorem neg_expansion {α : Type} (x : Net α) :
    negVisits x.size = splice x (.gate none none (.ret none)) := by
  rw [splice_eq]
  rfl

theorem join_expansion {α : Type} (x y : Net α) :
    let z : Net (Option (Option α)) := .gate (some none) none (.ret none)
    joinVisits x.size y.size = walk y + splice (y.rename some) z +
      splice x ((y.rename some).bind z) := by
  intro z
  rw [walk_eq,splice_eq,splice_eq,Net.size_bind,Net.size_rename]
  rfl

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

