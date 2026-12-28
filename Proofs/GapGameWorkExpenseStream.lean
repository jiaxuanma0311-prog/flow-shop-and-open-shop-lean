import GapGameWorkExpenseAccess
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
open RankCost
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {M : Bundle} {T a A C k : ℕ} {P : Tight M T a} {x : M.X}
    (s : Source M T a) (D : Decoder (length T a) T A C k (Alphabet M))

/-- With operands built once before NAND.compare, each lookup operand
    visits the augmented alphabet and reads every bit for each label. -/
def operands (t : Table P x (Field M)) (v : P.toCompact.Slots x) : ℕ :=
  if t.flag v then
    match v with
    | .inl _ => 3
    | .inr (.inl _) => 2
    | .inr (.inr (.inl _)) => 2
    | .inr (.inr (.inr (.inl _))) => 1
    | .inr (.inr (.inr (.inr (.inl _)))) => 1
    | .inr (.inr (.inr (.inr (.inr _)))) => 2
  else 0

theorem operands_le (t : Table P x (Field M)) (v : P.toCompact.Slots x) :
    operands t v ≤ 3 := by
  rcases v with (v|v|v|v|v|v) <;> simp only [operands] <;> split <;> decide

def nand (t : Table P x (Field M)) :=
  t.points.items.length * (2*t.old.items.length) +
    (t.slots.items.map (operands t)).sum

def lookups (q : Physical D) :=
  letI := s.eqX
  (s.state.order.X.items.map fun x => nand ((s.prepare q).table x)).sum

def chips :=
  s.state.order.E.items.length * (s.state.I.items.length * D.seed.items.length)

def sweep : List (In M) :=
  ((rows s).prod (Index.fin (columns M))).items

def allProof : List (Out D) :=
  ((Index.fin (Fintype.card D.D.S)).prod (Index.fin (degree (length T a) A+1))).items

def cutoff : List (Out D) :=
  let i : Fin (Fintype.card D.D.S) := ⟨_,Nat.sub_lt Fintype.card_pos (by decide : 0 < 1)⟩
  (List.finRange (degree (length T a) A+1)).map fun j => (i,j)

/-- The equality tests in the NAND calls, then a pass over all output
    choices per local chip to populate its selected-wire table.
    The proof matrix supplies the digits, and each guard needs just
    the last row, by endpoint. No gate-mask reevaluation is charged. -/
def stream (q : Physical D) : Requests M D :=
  ⟨(List.replicate (lookups s D q+chips s D) (sweep s)).flatten,
    allProof D ++ (List.replicate (chips s D) (cutoff D)).flatten⟩

theorem repeated {Y : Type} (n : ℕ) (l : List Y) :
    (List.replicate n l).flatten.length = n*l.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem counts (q : Physical D) :
    requests D (stream s D q) =
    (lookups s D q+chips s D) * (marked M * columns M) +
    (Fintype.card D.D.S * (degree (length T a) A+1) +
      chips s D * (degree (length T a) A+1)) := by
  simp only [requests,stream,repeated,List.length_append,cutoff,List.length_map,
    List.length_finRange,sweep,allProof,Index.size,Fintype.card_prod,Fintype.card_fin]

theorem table_read (q : Physical D) :
    letI := s.eqX
    ∀ x y j, (pull s (fill (marked M) (columns M)).1 (y,j)).1 =
      ((s.prepare q).table x).bits y j := by
  intro x y j
  exact (pulls s D q (y,j)).1

theorem chip_guard (q : Physical D) (j : Fin (degree (length T a) A+1)) :
    probe (fill (Fintype.card D.D.S) (degree (length T a) A+1)).1
      (Fintype.card D.D.S-1) j.val =
        limit ((Index.fin (Fintype.card D.D.S)).via D.number.symm) q.key.words j :=
  endpoint _ D.D.alphabet D.number j

#print axioms counts
#print axioms chip_guard
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Expense
