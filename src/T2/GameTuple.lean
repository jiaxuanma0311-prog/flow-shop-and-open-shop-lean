import GapGameWorkBuildFinal

namespace FinalT2.GameTuple
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open Build NAND SharpFlow.Advice.Eliminate.Net
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8000
variable {M : Bundle} {T a : ℕ} (s : Source M T a)
    (degrees : M.game.LocalSizes T a)

/-- Every edge has its own transcript slot within its right endpoint.
    The order is the one used for the actual indexed output. -/
def slotAt (y : M.Y) (e : M.game.Incoming y) : Fin (T^24) := by
  letI := s.eqE
  letI := s.eqY
  let I := s.state.order.E.fibre M.game.right y
  exact ⟨(I.rank e).val, (I.rank e).isLt.trans_le
    (I.size.le.trans (card_irrel.le.trans (degrees.2 y)))⟩

theorem slot_unique (y : M.Y) : Function.Injective (slotAt s degrees y) := by
  letI := s.eqE
  letI := s.eqY
  intro e f eq
  exact (s.state.order.E.fibre M.game.right y).rank.injective
    (Fin.ext (congrArg (@Fin.val (T^24)) eq))

def chosen (x : M.X) : Tight.Old M x :=
  letI := s.eqX
  Data.anchor s.state x

abbrev Bit := s.state.P.J ⊕ (Fin (T^24) × s.state.P.I)
abbrev Right := Bit s → Bool
abbrev Tuple (x : M.X) := Tight.Old M x → Right s
abbrev Terminal (x : M.X) := Bool ⊕ (Tight.Old M x × Bit s)
abbrev Row (x : M.X) := s.state.P.toCompact.Slots x

def witness (x : M.X) (w : Tuple s x) (i : s.state.P.I) : Bool :=
  let e := chosen s x
  w e (.inr (slotAt s degrees _ (M.game.home e.val), i))

def loaded (x : M.X) (w : Tuple s x) : Terminal s x → Bool :=
  Sum.elim id fun z => w z.1 z.2

def accepts (x : M.X) (w : Tuple s x) :=
  (s.state.P.net.net x).Accept s.state.P.net.o (witness s degrees x w) ∧
    ∀ e : Tight.Old M x, ∀ j, witness s degrees x w (s.state.P.net.wires e j) = w e (.inl j)

def flag (x : M.X) (t : Row s x) :=
  letI := s.eqI
  @decide _ (Mask.active (s:=s.state) x (s.masks x) t)

def pin (x : M.X) (i : s.state.P.I) : NAND (Terminal s x) :=
  .ret (.inr (chosen s x,.inr (slotAt s degrees _ (M.game.home (chosen s x).val), i)))

def clause (x : M.X) : Row s x → NAND (Terminal s x)
  | .inl (i,j,k) => NAND.compare (pin s degrees x k) ((pin s degrees x i).conj (pin s degrees x j))
  | .inr (.inl (i,j)) => NAND.compare (pin s degrees x j) (pin s degrees x i).neg
  | .inr (.inr (.inl (i,j))) => NAND.compare (pin s degrees x j) (pin s degrees x i)
  | .inr (.inr (.inr (.inl i))) => NAND.compare (pin s degrees x i) (.ret (.inl true))
  | .inr (.inr (.inr (.inr (.inl i)))) => NAND.compare (pin s degrees x i) (.ret (.inl false))
  | .inr (.inr (.inr (.inr (.inr (e,j,i))))) =>
      NAND.compare (pin s degrees x i) (.ret (.inr (e,.inl j)))

def active (x : M.X) (t : Row s x) : NAND (Terminal s x) :=
  if flag s x t then clause s degrees x t else .ret (.inl true)

def rows (x : M.X) : Index (Row s x) :=
  letI := s.eqX
  Data.slots s.state x

def circuit (x : M.X) : NAND (Terminal s x) :=
  meet (.inl true) (active s degrees x) (rows s x).items

theorem checker (x : M.X) (w : Tuple s x) :
    (circuit s degrees x).run (loaded s x w) = true ↔ accepts s degrees x w := by
  have fact (t : Row s x) :
      (active s degrees x t).run (loaded s x w) = true ↔
      (s.state.P.toCompact.entry x t → (clause s degrees x t).run (loaded s x w) = true) := by
    letI := s.eqI
    letI := Mask.active (s:=s.state) x (s.masks x) t
    unfold active flag
    split
    · next h => simp [of_decide_eq_true h]
    · next h => simp [of_decide_eq_false (Bool.eq_false_iff.mpr h),run,loaded]
  have get (i : s.state.P.I) :
      (pin s degrees x i).run (loaded s x w) = witness s degrees x w i := rfl
  rw [circuit,meet_all _ _ _ _ rfl]
  simp_rw [fact]
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · exact (NAND.compare_yes _ _ _).mp
        (h (.inr (.inr (.inr (.inl s.state.P.net.o)))) (.inr rfl))
    · intro i j k hij
      simpa only [clause,NAND.compare_yes,conj_eval,get] using h (.inl (i,j,k)) hij
    · intro i j hij
      simpa only [clause,NAND.compare_yes,neg_eval,get] using h (.inr (.inl (i,j))) hij
    · intro i j hij
      exact (NAND.compare_yes _ _ _).mp (h (.inr (.inr (.inl (i,j)))) hij)
    · intro i hi
      exact (NAND.compare_yes _ _ _).mp (h (.inr (.inr (.inr (.inl i)))) (.inl hi))
    · intro i hi
      exact (NAND.compare_yes _ _ _).mp (h (.inr (.inr (.inr (.inr (.inl i))))) hi)
    · intro e j
      exact (NAND.compare_yes _ _ _).mp
        (h (.inr (.inr (.inr (.inr (.inr (e,j,s.state.P.net.wires e j)))))) rfl)
  · rintro ⟨v,p⟩ (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩) h <;>
      simp only [clause,NAND.compare_yes,conj_eval,neg_eval,get]
    · exact v.band _ _ _ h
    · exact v.bnot _ _ h
    · exact v.copy _ _ h
    · exact Or.elim h (v.one _) fun hi => hi.symm ▸ v.ok
    · exact v.zero _ h
    · change s.state.P.net.wires e j = i at h
      subst i
      exact p e j

open scoped Classical

theorem bits (ht : 16 ≤ T) (ha : 225 ≤ a) :
    Fintype.card (Bit s) ≤ T^(9*a+25) := by
  have j := s.state.P.pins.trans
    (Nat.pow_le_pow_right (by omega : 0 < T) (by omega : 9 ≤ 9*a+24))
  have i := Nat.mul_le_mul_left (T^24) s.state.P.tape
  rw [←pow_add,add_comm 24] at i
  unfold Bit
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,show 9*a+25 = 9*a+24+1 by omega,
    pow_succ T (9*a+24)]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ ht)

theorem tuple_size (ht : 16 ≤ T) (ha : 225 ≤ a) (x : M.X) :
    Fintype.card (Tight.Old M x × Bit s) ≤ T^(18*a+25) := by
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul (s.state.P.degree x) (bits s ht ha)).trans ?_
  rw [←pow_add,show 9*a+(9*a+25) = 18*a+25 by omega]

theorem described (ht : 16 ≤ T) (ha : 225 ≤ a) (x : M.X) :
    records (circuit s degrees x) ≤ 2^(T^a) ∧
    records (circuit s degrees x) * (4+2*T^a) ≤ T^(30*a) := by
  have step (t : Row s x) : (active s degrees x t).size ≤ 13 := by
    unfold active
    split
    · rcases t with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩) <;>
        simp [clause,compare_size,pin,size,size_conj,size_neg]
    · simp [size]
  have c : (circuit s degrees x).size ≤ T^(28*a+1) := by
    refine (meet_size _ _ _ step).trans ?_
    rw [(rows s x).size,pow_succ T (28*a)]
    exact Nat.mul_le_mul (s.state.P.toCompact.records x ht (by omega)) (by omega)
  have t := (tuple_size s ht ha x).trans
    (Nat.pow_le_pow_right (by omega : 0 < T) (by omega : 18*a+25 ≤ 28*a+1))
  have r : records (circuit s degrees x) ≤ T^(28*a+42) := by
    have b : 1 ≤ T^(28*a+1) := Nat.pow_pos (by omega)
    rw [records,Fintype.card_sum,Fintype.card_bool]
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < T)
      (by omega : 28*a+1+1 ≤ 28*a+42))
    rw [pow_succ T (28*a+1)]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ ht)
  refine ⟨r.trans (addresses ht ha),?_⟩
  have mult : 4+2*T^a ≤ T^(a+1) := by
    have pos : 1 ≤ T^a := Nat.pow_pos (by omega)
    rw [pow_succ T a]
    exact le_trans (by omega) (Nat.mul_le_mul_left _ ht)
  refine (Nat.mul_le_mul r mult).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms checker
#print axioms described
end FinalT2.GameTuple


