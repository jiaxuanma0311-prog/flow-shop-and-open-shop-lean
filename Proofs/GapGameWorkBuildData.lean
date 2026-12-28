import GapGameWorkBuildSize
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
variable {M : Bundle} {T a : ℕ} {P : Tight M T a} {x : M.X}

abbrev Alphabet (M : Bundle) := M.S × Bool
abbrev Field (M : Bundle) := Fin (Batch.scaleWidth M + 1)

/-- A concrete gate table on a fixed edge, symbol and tape order. -/
structure Data (s : State M T a) where
  letters : Index M.S
  eqS : DecidableEq M.S
  flags : ∀ x, s.P.toCompact.Slots x → Bool
  stored : ∀ x t, flags x t = true ↔ s.P.toCompact.entry x t

variable {s : State M T a} [DecidableEq M.X]
namespace Data

variable (s : State M T a)

def incident (x : M.X) : Index (Tight.Old M x) :=
  s.order.E.fibre M.game.left x

def anchor (x : M.X) : Tight.Old M x :=
  letI := s.cover x
  first (incident s x)

def positions (x : M.X) : Index (s.P.Position x) :=
  (incident s x).prod s.I

def slots (x : M.X) : Index (s.P.toCompact.Slots x) :=
  let pairs := s.I.prod s.I
  let output := (incident s x).prod (s.J.prod s.I)
  (s.I.prod pairs).sum (pairs.sum (pairs.sum (s.I.sum (s.I.sum output))))

variable {s} (D : Data s)
/-- Edge labels use the preceding field order. The extra bit is the low bit. -/
def ordinal : Alphabet M ≃ Fin (Fintype.card (Alphabet M)) :=
  letI := D.eqS
  Build.number (D.letters.prod Index.bool)

def bits : Alphabet M ↪ (Field M → Bool) := Raw.coded _ D.ordinal

omit [DecidableEq M.X] in
theorem coding : D.bits = Raw.coded (Alphabet M) D.ordinal := rfl

def table (x : M.X) : Table s.P x (Field M) where
  symbols := D.letters.prod Index.bool
  columns := Index.fin _
  bits := D.bits
  old := s.J
  points := positions s x
  slots := slots s x
  flag := D.flags x
  correct := D.stored x

def gates (x : M.X) := (D.table x).emit (anchor s x)

def input (s : State M T a) (x : M.X) :=
  Table.test s.P x (anchor s x)

omit [DecidableEq M.X] in
theorem cols (s : State M T a) (ht : 16 ≤ T) : Fintype.card (Field M) ≤ T^10 := by
  rw [Fintype.card_fin]
  exact (Raw.standard_width _).trans (s.P.alphabet (by omega))

theorem count (ht : 16 ≤ T) (ha : 225 ≤ a) (x : M.X) :
    records (D.gates x) ≤ T^(28*a+42) := by
  have v := (D.table x).emit_size ht ha (cols s ht) (anchor s x)
  have t : Fintype.card (s.P.Terminal x (Field M)) ≤ T^(28*a+40) :=
    card_irrel.le.trans (s.P.terminals x ht ha (cols s ht))
  have b : 1 ≤ T^(28*a+40) := Nat.pow_pos (by omega)
  have high : 256 ≤ T^2 := Nat.pow_le_pow_left ht 2
  change Fintype.card (s.P.Terminal x (Field M)) + ((D.table x).emit (anchor s x)).size + 1 ≤ _
  rw [show 28*a+42 = (28*a+40)+2 by omega,pow_add T (28*a+40)]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ high)

def description (ht : 16 ≤ T) (ha : 225 ≤ a) (x : M.X) :
    Description (length T a) (input s x) D.ordinal where
  axis := positions s x
  net := D.gates x
  width := T^a
  wide := (D.count ht ha x).trans (addresses ht ha)
  size := by
    have mult : 4+2*T^a ≤ T^(a+1) := by
      have pos : 1 ≤ T^a := Nat.pow_pos (by omega)
      rw [pow_succ T a]
      exact le_trans (by omega) (Nat.mul_le_mul_left _ ht)
    refine (Nat.mul_le_mul (D.count ht ha x) mult).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  ok := by
    intro y
    have eq : (Sum.elim id (fun z : s.P.Position x × Field M =>
        Raw.coded (Alphabet M) D.ordinal (y z.1) z.2)) = s.P.load x (D.table x).bits y := by
      rw [←D.coding]
      funext i
      rcases i with b|⟨z,i⟩ <;> rfl
    rw [eq]
    exact (D.table x).emit_ok y _

#print axioms description
end Data
end FlowShop.Game.Projection.Bundle.Apply.Work.Build


namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open Classical
noncomputable section
variable {M : Bundle} {T a n A : ℕ} {P : Tight M T a} {D : Deck n A}

theorem encode (P : Tight M T a) (x : M.X) (anchor : Tight.Old M x)
    {w : M.E → M.S} (hw : P.toCompact.allowed x w) :
    ∃ y : P.Word x, Table.test P x anchor y ∧ ∀ p : P.Position x, (y p).1 = w p.1 := by
  obtain ⟨v,accept,h⟩ := hw
  let y : P.Word x := fun p => (w p.1, v p.2)
  have eq (e : M.E) (he : M.game.left e = x) : P.underlying x y e = w e := by
    rw [Tight.underlying,dif_pos he]
  refine ⟨y,⟨fun p => (eq _ p.1.property).symm,?_⟩,fun _ => rfl⟩
  rintro (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩)
  · exact accept.band _ _ _
  · exact accept.bnot _ _
  · exact accept.copy _ _
  · exact fun p => Or.elim p (accept.one _) (fun ep => ep.symm ▸ accept.ok)
  · exact accept.zero _
  · intro hi
    change P.net.wires e j = i at hi
    subst i
    change v _ = P.net.bits (P.underlying x y e) j
    rw [eq e e.property]
    exact congrFun (h _ e.property) j
theorem decode (P : Tight M T a) (x : M.X) {anchor : Tight.Old M x}
    {w : P.Word x} (hw : Table.test P x anchor w) :
    P.toCompact.allowed x (P.underlying x w) ∧
    ∀ p : P.Position x, P.underlying x w p.1 = (w p).1 :=
  ⟨(P.toCompact.records_exact x _).mpr ⟨_,hw.2⟩,fun p => (hw.1 p).symm⟩

abbrev Pack (P : Tight M T a) (D : Deck n A) (F : ∀ x, Tight.Old M x) :=
  ∀ x, Local D T (Table.test P x (F x))

namespace Pack
variable {F : ∀ x, Tight.Old M x} (L : Pack P D F)
abbrev Seed (P : Tight M T a) (D : Deck n A) := P.I × D.R

def access (e : M.E) (s : Seed P D) (j : D.J) : M.X × D.Z :=
  (M.game.left e,(L (M.game.left e)).ask (⟨e,rfl⟩,s.1) s.2 j)
abbrev Used := {z : M.X × D.Z // ∃ e s j, L.access e s j = z}

def decoder : M.game.Decoder (Seed P D) D.J D.S L.Used where
  q e s j := ⟨L.access e s j,e,s,j,rfl⟩
  onto := by
    rintro ⟨z,e,s,j,h⟩
    exact ⟨e,s,j,Subtype.ext h⟩
  sym e s row := ((L (M.game.left e)).dec (⟨e,rfl⟩,s.1) s.2 row).map Prod.fst

theorem query {x : M.X} (e : M.E) (he : M.game.left e = x) (i : P.I) (ρ : D.R)
    (j : D.J) :
    L.access e (i,ρ) j = (x,(L x).ask (⟨e,he⟩,i) ρ j) := by
  subst x
  rfl

theorem symbol {x : M.X} (e : M.E) (he : M.game.left e = x) (i : P.I) (ρ : D.R)
    (f : D.J → D.S) :
    L.decoder.sym e (i,ρ) f = ((L x).dec (⟨e,he⟩,i) ρ f).map Prod.fst := by
  subst x
  rfl

theorem perfect (x : M.X) (w : M.E → M.S) (hw : P.toCompact.allowed x w) :
    ∃ f : L.Used → D.S, ∀ e, M.game.left e = x → ∀ s,
      L.decoder.sym e s (fun j => f (L.decoder.q e s j)) = some (w e) := by
  obtain ⟨y,ok,h⟩ := encode P x (F x) hw
  obtain ⟨f,read⟩ := (L x).perfect y ok
  refine ⟨fun z => f z.val.2,?_⟩
  rintro e he ⟨i,ρ⟩
  rw [L.symbol e he]
  change ((L x).dec _ ρ (fun j => f (L.access e (i,ρ) j).2)).map _ = _
  simp only [L.query e he,read]
  exact congrArg some (h (⟨e,he⟩,i))

def fill (f : L.Used → D.S) (x : M.X) (z : D.Z) : D.S :=
  if h : ∃ e s j, L.access e s j = (x,z) then f ⟨(x,z),h⟩ else Classical.arbitrary D.S

theorem filled (f : L.Used → D.S) {x : M.X} (e : M.E) (he : M.game.left e = x)
    (i : P.I) (ρ : D.R) (j : D.J) :
    L.fill f x ((L x).ask (⟨e,he⟩,i) ρ j) = f (L.decoder.q e (i,ρ) j) := by
  rw [fill,dif_pos (show ∃ u s k, L.access u s k = (x,_) from ⟨e,(i,ρ),j,L.query e he i ρ j⟩)]
  exact congrArg f (Subtype.ext (L.query e he i ρ j).symm)

theorem sound : P.toCompact.localList L.decoder T := by
  intro f x
  obtain ⟨Y,c,valid,nn,bad,total⟩ := (L x).robust (L.fill f x)
  let list (l : Fin (2*T)) : M.E → M.S :=
    match Y l with
    | some w => P.underlying x w
    | none => fun _ => Classical.arbitrary M.S
  let cap (s : Seed P D) (e : M.E) :=
    if he : M.game.left e = x then c s.2 (⟨e,he⟩,s.1) else 0
  refine ⟨list,cap,?_,?_,cap_total (P:=P) (D:=D) x ⟨F x⟩ c total⟩
  · intro s e
    unfold cap
    split
    · exact nn _ _
    · exact le_rfl
  · rintro ⟨i,ρ⟩ e he row s decoded notListed
    rw [L.symbol e he] at decoded
    obtain ⟨out,read,eq⟩ := Option.map_eq_some_iff.mp decoded
    have missed : ¬ ∃ l w, Y l = some w ∧ w (⟨e,he⟩,i) = out := by
      rintro ⟨l,w,hw,y⟩
      obtain ⟨ok,agree⟩ := decode P x (valid l w hw)
      apply notListed
      refine ⟨l,?_⟩
      simp only [list,hw]
      exact ⟨ok,(agree (⟨e,he⟩,i)).trans ((congrArg Prod.fst y).trans eq)⟩
    have h := bad ρ (⟨e,he⟩,i) row out read missed
    simp only [L.filled f e he i ρ] at h
    unfold cap
    rw [dif_pos he]
    exact h

#print axioms sound
end Pack
end
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
