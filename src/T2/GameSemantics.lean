import T2.GameTuple
import T2.GameRepeat

namespace FinalT2.GameTuple
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open Build
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 10000

variable {M : Bundle} {T a : ℕ} (s : Source M T a)
    (degrees : M.game.LocalSizes T a)

def ix (x : M.X) (e : Tight.Old M x) : Fin (T^(9*a)) := by
  letI := s.eqE
  letI := s.eqX
  let I := Data.incident s.state x
  exact ⟨(I.rank e).val, (I.rank e).isLt.trans_le
    (I.size.le.trans (card_irrel.le.trans (s.state.P.degree x)))⟩

theorem ix_unique (x : M.X) : Function.Injective (ix s x) := by
  letI := s.eqE
  letI := s.eqX
  intro e f eq
  exact (Data.incident s.state x).rank.injective
    (Fin.ext (congrArg (@Fin.val (T^(9*a))) eq))

abbrev Left := Fin (T^(9*a)) → Right s

/-- All right labels are ordinary bit strings. For every incident
    edge, the left label has one reserved slot in the tuple. -/
def game : Projection M.E M.X M.Y (Left s) (Right s) where
  left := M.game.left
  right := M.game.right
  valid x w := accepts s degrees x (w ∘ ix s x)
  proj e w := w (ix s _ ⟨e,rfl⟩)
  onto := M.game.onto

def bundle : Bundle where
  E := M.E
  X := M.X
  Y := M.Y
  S := Right s
  L := Left s
  game := game s degrees

theorem label_size (ht : 16 ≤ T) (ha : 225 ≤ a) :
    Fintype.card (Fin (T^(9*a)) × Bit s) ≤ T^(30*a) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ (bits s ht ha)).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- A satisfying labeling records, at each right vertex, the
    compatible transcripts at its incoming edge occurrences. -/
theorem complete (good : M.game.Perfect) : (game s degrees).Perfect := by
  obtain ⟨a₀,b,valid,agree⟩ := good
  let P := s.state.P.net
  let v (x : M.X) := P.transcript x (a₀ x)
  let bySlot (y : M.Y) (k : Fin (T^24)) :=
    Function.invFun (slotAt s degrees y) k
  let right (y : M.Y) : Right s := Sum.elim (P.bits (b y))
    (fun z => v (M.game.left (bySlot y z.1).val) z.2)
  let left (x : M.X) (j : Fin (T^(9*a))) :=
    letI := s.state.cover x
    right (M.game.right (Function.invFun (ix s x) j).val)
  have localOK (x : M.X) (e : Tight.Old M x) :
      left x (ix s x e) = right (M.game.right e) := by
    letI := s.state.cover x
    unfold left
    rw [Function.leftInverse_invFun (ix_unique s x) e]
  have recover (x : M.X) : witness s degrees x (left x ∘ ix s x) = v x := by
    funext i
    unfold witness
    dsimp only [Function.comp_apply]
    rw [localOK]
    change v (M.game.left (bySlot _ (slotAt s degrees _ (M.game.home (chosen s x).val))).val) i = _
    unfold bySlot
    rw [Function.leftInverse_invFun (slot_unique s degrees _) _]
    exact congrArg (fun u => v u i) (chosen s x).property
  refine ⟨left,right,?_,fun e => localOK _ ⟨e,rfl⟩⟩
  intro x
  change accepts s degrees x (left x ∘ ix s x)
  rw [accepts,recover]
  refine ⟨(P.transcript_spec x _ (valid x)).1,?_⟩
  intro e j
  rw [Function.comp_apply, localOK]
  have h := (P.transcript_spec x _ (valid x)).2 e e.property
  have eq := agree e
  rw [e.property] at eq
  rw [eq] at h
  exact congrFun h j

/-- Even for empty local acceptance sets, any hit decodes to a
    satisfied original edge. Neither transcript search nor an oracle
    for local satisfiability is used by the reduction. -/
theorem sound {v : ℝ} (bad : M.game.RobustSound v) : (game s degrees).RobustSound v := by
  intro f g
  let P := s.state.P.net
  let z (x) := witness s degrees x (f x ∘ ix s x)
  let left x := P.label x (z x)
  let right y := Function.invFun P.bits (fun j => g y (.inl j))
  refine (avg_mono ?_).trans (bad left right)
  intro e
  apply ind_mono
  rintro ⟨valid,hit⟩
  have h := P.label_spec (M.game.left e) (z _) valid.1
  refine ⟨h.1,?_⟩
  have eq : P.bits (M.game.proj e (left (M.game.left e))) =
      fun j => g (M.game.right e) (.inl j) := by
    refine (h.2 e rfl).trans ?_
    funext j
    exact (valid.2 ⟨e,rfl⟩ j).trans (congrFun hit (.inl j))
  exact ((congrArg (Function.invFun P.bits) eq).symm.trans
    (Function.leftInverse_invFun P.bits.injective _)).symm

#print axioms complete
#print axioms sound
end
end FinalT2.GameTuple
