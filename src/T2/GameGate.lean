import T2.GameArithmetic
namespace FinalT2.GamePaper.Table
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work Build
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 7200

abbrev Tape (I J : Type) (n q d : ℕ) :=
  Cell I (J × Node n q d) (J × Op n q d) (ZMod q)
variable {I J : Type} {n q d : ℕ} [Fact q.Prime]
  (N : Net I) (port : J → Fin n → ZMod q → I)

def gates (d : ℕ) : Program I (J × Node n q d) (J × Op n q d) (ZMod q) where
  base := N
  init v k := k = 0 ∧ ((∃ i, v.2 = box 0 i) ∨ (∃ t, v.2 = acc t 0))
  input v k i := ∃ t, v.2 = pipe t 0 ∧ i = port v.1 t k
  equal v w := ∃ j, v.2 = acc (.inr j) (Fin.last (d+1)) ∧
      w = (v.1,box (Fin.last n) j)
  a r := (r.1,lhs r.2)
  b r := (r.1,rhs r.2)
  c r := (r.1,dst r.2)
  applyOp r := evaluate r.2

def allState (u : J → Fin n → Bool) (v : J × Node n q d) := state (u v.1) v.2

def Input (z : I → Bool) (u : J → Fin n → Bool) : Prop :=
  ∀ j t k, z (port j t k) = decide (k = ((u j t).toNat : ZMod q))

variable {z : I → Bool} {u : J → Fin n → Bool}

theorem digit_zero (q i : ℕ) : digit q 0 i = 0 := by
  induction i with
  | zero => simp [digit]
  | succ i ih => simp [digit,ih]

theorem run (dim : d < q) (good : Input port z u) :
    (gates N port d).Trace z (allState u) := by
  constructor
  · rintro v _ ⟨rfl,⟨i,h⟩|⟨k,h⟩⟩
    · simp [allState,h,box,state,prefixValue,digit_zero]
    · simp [allState,h,acc,state,partialSum]
  · rintro v k _ ⟨t,h,rfl⟩
    rw [allState,h]
    exact good v.1 t k
  · rintro v _ ⟨j,h,rfl⟩
    rw [allState,h]
    exact done_inv (u v.1) dim j
  · exact fun r => state_step (u r.1) r.2

variable {yes : I} {w : Tape I J n q d → Bool}
  (ok : (gates N port d).net.Accept (pin yes) w)
  (tr : (gates N port d).Trace (w ∘ pin) (allState u))
include ok tr in
theorem recorded (j : J) (v : Node n q d) : Seen w (allState u) (j,v) := by
  let P := gates N port d
  let S (v : Node n q d) := Seen w (allState u) (j,v)
  have next (r : Op n q d) : S (lhs r) → S (rhs r) → S (dst r) :=
    P.step ok tr (j,r)
  have push (t : Fin n) (prev : ∀ i, S (box t.castSucc i)) :
      ∀ i, S (pipe t i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      exact P.load ok tr (fun k => ⟨port j t k,t,rfl,rfl⟩)
    | succ i ih =>
      exact next (.inl (true,t,i)) (prev i) ih
  have init (t : Fin (n+1)) : ∀ i, S (box t i) := by
    induction t using Fin.induction with
    | zero =>
      intro i
      exact P.start ok tr (k:=0) ⟨rfl,.inl ⟨i,rfl⟩⟩
    | succ t ih =>
      intro i
      exact next (.inl (false,t,i)) (ih i) (push t ih i.castSucc)
  have add (k : Kind q d) (prev : ∀ i, S (source i k)) :
      ∀ i, S (acc k i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      exact P.start ok tr (k:=0) ⟨rfl,.inr ⟨k,rfl⟩⟩
    | succ i ih =>
      exact next (.inr (k,i)) ih (prev i)
  have points (x : ZMod q) : ∀ i, S (acc (.inl x) i) :=
    add (.inl x) (fun i => init _ i)
  rcases v with (⟨t,i⟩|⟨t,i⟩|⟨x|l,i⟩)
  · exact init _ _
  · exact push _ (init _) _
  · exact points _ _
  · exact add (.inr l) (fun i => points i.val _) _

def output (n d : ℕ) (j : J) (h v : ZMod q) : Tape I J n q d :=
  atV (j,acc (.inl h) (Fin.last (d+1))) v

include ok tr in
theorem evaluated (j : J) (h v : ZMod q) :
    w (output n d j h v) =
      decide (v = InterpolationCheck.atPoint (inputValue (u j) q d) h) := by
  rw [← done_eval]
  exact recorded N port ok tr j (acc (.inl h) (Fin.last (d+1))) v

def mask [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    (d : ℕ) (b : Mask N) : Mask (gates N port d).net := by
  letI : ∀ v k, Decidable ((gates N port d).init v k) := by
    intros; simp only [gates]; infer_instance
  letI : ∀ v k i, Decidable ((gates N port d).input v k i) := by
    intros; simp only [gates]; infer_instance
  letI : DecidableRel (gates N port d).equal := by
    intros; simp only [gates]; infer_instance
  exact (gates N port d).mask b

#print axioms run
#print axioms evaluated
#print axioms mask
end FinalT2.GamePaper.Table
