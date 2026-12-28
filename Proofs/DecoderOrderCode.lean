import DecoderOrderNames

namespace SharpFlow.Advice.Eliminate.GamePoly.Decode
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open UniformWork Work.Build Slots
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 6200

variable {L : Class} {m : Native L}

namespace Order

variable {X : Type} (I : Work.Index X)

/-- Ordinary ordered pins use the input coordinate and its bit, both
    zero-based. Unknown names, invalid ordinals and missing columns
    default to a false terminal. No equality operation on X is needed. -/
def pin (width : ℕ) : W → Bool ⊕ X × Fin width
  | .bit b => .inl b
  | .pair (.nat i) (.nat j) =>
    match I.items[i]? with
    | some x => if h : j < width then .inr (x,⟨j,h⟩) else .inl false
    | none => .inl false
  | _ => .inl false

theorem pin_left [DecidableEq X] {S : Type} [Fintype S] :
    Function.LeftInverse (pin I (Bundle.Apply.degree (Fintype.card S) 1 + 1))
      (localName (S:=S) (addr I)) := by
  rintro (b|⟨x,j⟩)
  · rfl
  · have loc : I.items[idx I x]? = some x := by
      rw [List.getElem?_eq_getElem (idx_lt I x)]
      exact congrArg some (I.rank.symm_apply_apply x)
    simp only [localName,addr,pin,loc,dif_pos j.isLt]

theorem lookup [DecidableEq X] {S : Type} [Fintype S] {loc : X → W}
    (inj : Function.Injective loc) (q : Bool ⊕ X × Fin (Bundle.Apply.degree (Fintype.card S) 1+1)) :
    payload (tab I loc) (localName (S:=S) loc q) =
      localName (S:=S) (addr I) q := by
  rcases q with b|⟨x,j⟩
  · cases b <;> rfl
  · simp [localName,payload,paired,W.fst,W.snd,W.num,addr]
    simpa only [tab_list] using Book.locate I inj x

theorem transport {A : Type} (names u : W) (d : W → A) (s : List (NAND A)) :
    Polish.run d (token names u) s =
      Polish.run (fun w => d (payload names w)) u s := by
  cases u with
  | nil => rfl
  | nat i => rfl
  | pair a b =>
    simp only [token,paired,W.fst,W.snd,decide_eq_true_eq,if_true]
    rfl
  | bit b =>
    cases b
    · cases s with
      | nil => rfl
      | cons x xs => cases xs <;> rfl
    · cases s <;> rfl

theorem parse {A : Type} (names : W) (ws : List W) (d : W → A) :
    (ws.map (token names)).foldr (Polish.run d) [] =
      ws.foldr (Polish.run fun w => d (payload names w)) [] := by
  induction ws with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih,transport]

variable {n : ℕ} {S : Type} [Fintype X] [Fintype S] [Nonempty S]
    {f : (X → S) → Prop} {ord : S ≃ Fin (Fintype.card S)}
    {b : Work.Description n f ord} {loc : X → W} {raw : W}

/-- The new tape works for every left inverse of the ordinal names. -/
theorem coded [DecidableEq X] (valid : Coded loc raw b) :
    Coded (addr b.axis) (code (tab b.axis loc) raw) b := by
  refine ⟨fun x y => (addr_eq b.axis x y).mp,?_⟩
  intro d left
  rw [code,list_seq,parse]
  refine valid.2 _ ?_
  intro q
  exact (congrArg d (lookup b.axis (S:=S) valid.1 q)).trans (left q)

/-- The decoder uses just one parser with a fixed invalid-pin convention. -/
theorem parsed (valid : Coded loc raw b) :
    (code (tab b.axis loc) raw).list.foldr
      (Polish.run (pin b.axis (Bundle.Apply.degree (Fintype.card S) 1+1))) [] = [b.net] := by
  classical
  exact (coded valid).2 _ (pin_left b.axis)

end Order

end SharpFlow.Advice.Eliminate.GamePoly.Decode
