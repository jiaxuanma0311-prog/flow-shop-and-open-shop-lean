import T2.GameGate
namespace FinalT2.GamePaper.Table
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 6200
variable {M : Bundle} {q d n A T a l : ℕ} [Fact q.Prime]
  {P : Tight M T a} {D : Deck n A} {num : D.S ≃ Fin (Fintype.card D.S)}
  {g : (D.J → D.S) → Option (M.S × Bool)}
  (B : Chip l (Raw.encoding D num) P.augmented g)

abbrev ChipTape (l : ℕ) (D : Deck n A) (K : Type) (q d : ℕ) :=
  Tape (Chip.Layout l D.J K (degree n A)) D.J (degree n A+1) q d

def arithmetic (q d : ℕ) [Fact q.Prime] : Net (ChipTape l D P.J q d) :=
  (gates B.extend Chip.field d).net

def yes : ChipTape l D P.J q d := pin (I:=Chip.Layout _ _ _ _) none
def symbol (i : P.J) : ChipTape l D P.J q d := pin (Chip.out i)

theorem input_value (x : D.S) :
    inputValue (Raw.encoding D num x) q d = coefficients num q d x := by
  have width : Fintype.card D.S ≤ 2^(degree n A+1) := D.alphabet.trans Nat.lt_log2_self.le
  change InterpolationCheck.word q d
    (prefixValue (Raw.Indexed.word (degree n A+1) (num x).val) (degree n A+1)) = _
  rw [pref_word _ _ ((num x).isLt.trans_le width)]
  rfl

theorem input_pins (z : Chip.Layout l D.J P.J (degree n A) → Bool)
    (r : D.J → D.S) (h : ∀ j i (v : ZMod q),
      z (Chip.field j i v) = decide (v = digits (Raw.encoding D num) (r j) i)) :
    Input (q:=q) Chip.field z (fun j => Raw.encoding D num (r j)) := by
  intro j i k
  rw [h]
  change decide (k = bit (Raw.encoding D num (r j) i)) = _
  cases e : Raw.encoding D num (r j) i <;> simp [bit,e]

theorem extract (dim : d < q) {z} (ok : (arithmetic B q d).Accept yes z) :
    ∃ r s, (g r).map Prod.fst = some s ∧ z ∘ symbol = P.net.bits s ∧
      ∀ j h v, z (output (degree n A+1) d j h v) =
        decide (v = (code num q d (r j)).eval h) := by
  let prog := gates B.extend (Chip.field (q:=q)) d
  obtain ⟨r,s,eq,co,h⟩ := B.project (q:=q) (prog.restrict ok)
  have tr := run B.extend Chip.field dim (input_pins (z ∘ pin) r h)
  refine ⟨r,s,eq,co,fun j k v => ?_⟩
  rw [evaluated B.extend Chip.field ok tr j k v,input_value,InterpolationCheck.atPoint_eq]
  rfl

theorem insert (dim : d < q) {r s} (h : (g r).map Prod.fst = some s) :
    ∃ z, (arithmetic B q d).Accept yes z ∧ z ∘ symbol = P.net.bits s ∧
      ∀ j h v, z (output (degree n A+1) d j h v) =
        decide (v = (code num q d (r j)).eval h) := by
  obtain ⟨z,ok,co,bit⟩ := B.supply (q:=q) h
  let prog := gates B.extend (Chip.field (q:=q)) d
  let u := fun j => Raw.encoding D num (r j)
  have tr := run B.extend Chip.field dim (input_pins z r bit)
  let v := prog.populate z (allState u)
  have accept := prog.supply ok tr
  refine ⟨v,accept,co,fun j k t => ?_⟩
  have e := evaluated B.extend Chip.field accept tr j k t
  rw [input_value,InterpolationCheck.atPoint_eq] at e
  exact e

#print axioms extract
#print axioms insert
end FinalT2.GamePaper.Table
