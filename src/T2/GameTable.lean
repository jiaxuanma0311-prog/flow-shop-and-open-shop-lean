import T2.GameInterpolation

namespace FinalT2.GamePaper.Table
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work Build
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 6000
set_option maxRecDepth 3500

/-- Each instruction has two one-hot inputs and one one-hot output.
    The private bits I store the decoder's own gate transcript. -/
structure Program (I V R K : Type) where
  base : Net I
  init : V → K → Prop
  input : V → K → I → Prop
  equal : V → V → Prop
  a : R → V
  b : R → V
  c : R → V
  applyOp : R → K → K → K

abbrev Cell (I V R K : Type) := Option (I ⊕ (V × K) ⊕ (R × K × K))
variable {I V R K : Type} [DecidableEq K] (P : Program I V R K)

def pin (i : I) : Cell I V R K := some (.inl i)
def atV (v : V) (k : K) : Cell I V R K := some (.inr (.inl (v,k)))
def hit (r : R) (k l : K) : Cell I V R K := some (.inr (.inr (r,k,l)))

def Program.net : Net (Cell I V R K) where
  band x y z :=
    (∃ i j k, P.base.band i j k ∧ x = pin i ∧ y = pin j ∧ z = pin k) ∨
    (∃ r k l, x = atV (P.a r) k ∧ y = atV (P.b r) l ∧ z = hit r k l) ∨
    (∃ r k l h, x = hit r k l ∧ y = atV (P.c r) h ∧
      z = if h = P.applyOp r k l then hit r k l else none)
  bnot x y := ∃ i j, P.base.bnot i j ∧ x = pin i ∧ y = pin j
  copy x y :=
    (∃ i j, P.base.copy i j ∧ x = pin i ∧ y = pin j) ∨
    (∃ v k i, P.input v k i ∧ x = pin i ∧ y = atV v k) ∨
    (∃ v w k, P.equal v w ∧ x = atV v k ∧ y = atV w k)
  one x := (∃ i, P.base.one i ∧ x = pin i) ∨ ∃ v k, P.init v k ∧ x = atV v k
  zero x := (∃ i, P.base.zero i ∧ x = pin i) ∨ x = none ∨
    ∃ v k l, P.init v l ∧ k ≠ l ∧ x = atV v k

def Program.populate (z : I → Bool) (f : V → K) : Cell I V R K → Bool
  | none => false
  | some (.inl i) => z i
  | some (.inr (.inl (v,k))) => decide (k = f v)
  | some (.inr (.inr (r,k,l))) => decide (k = f (P.a r)) && decide (l = f (P.b r))

structure Program.Trace (z : I → Bool) (f : V → K) : Prop where
  init : ∀ v k, P.init v k → f v = k
  input : ∀ v k i, P.input v k i → z i = decide (k = f v)
  equal : ∀ v w, P.equal v w → f v = f w
  applyOp : ∀ r, f (P.c r) = P.applyOp r (f (P.a r)) (f (P.b r))

variable {yes : I} {z : I → Bool} {f : V → K}
theorem Program.supply (ok : P.base.Accept yes z) (tr : P.Trace z f) :
    P.net.Accept (pin yes) (P.populate z f) := by
  refine ⟨ok.ok,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ (⟨i,j,k,h,rfl,rfl,rfl⟩|⟨r,k,l,rfl,rfl,rfl⟩|⟨r,k,l,h,rfl,rfl,rfl⟩)
    · exact ok.band _ _ _ h
    · rfl
    · by_cases hk : k = f (P.a r)
      · by_cases hl : l = f (P.b r)
        · subst k l
          rw [←tr.applyOp]
          split <;> rename_i he <;> simp [hit,atV,populate,he]
        · split <;> simp [hit,populate,hl]
      · split <;> simp [hit,populate,hk]
  · rintro _ _ ⟨i,j,h,rfl,rfl⟩
    exact ok.bnot _ _ h
  · rintro _ _ (⟨i,j,h,rfl,rfl⟩|⟨v,k,i,h,rfl,rfl⟩|⟨v,w,k,h,rfl,rfl⟩)
    · exact ok.copy _ _ h
    · exact (tr.input v k i h).symm
    · simp [atV,populate,tr.equal v w h]
  · rintro _ (⟨i,h,rfl⟩|⟨v,k,h,rfl⟩)
    · exact ok.one _ h
    · simp [atV,populate,tr.init v k h]
  · rintro _ (⟨i,h,rfl⟩|rfl|⟨v,k,l,h,n,rfl⟩)
    · exact ok.zero _ h
    · rfl
    · simp [atV,populate,tr.init v l h,n]

variable {w : Cell I V R K → Bool}
def Seen (w : Cell I V R K → Bool) (f : V → K) (v : V) : Prop :=
  ∀ k, w (atV v k) = decide (k = f v)

theorem Program.restrict (ok : P.net.Accept (pin yes) w) :
    P.base.Accept yes (w ∘ pin) :=
  ⟨ok.ok,fun i j k h => ok.band _ _ _ (.inl ⟨i,j,k,h,rfl,rfl,rfl⟩),
    fun i j h => ok.bnot _ _ ⟨i,j,h,rfl,rfl⟩,
    fun i j h => ok.copy _ _ (.inl ⟨i,j,h,rfl,rfl⟩),
    fun i h => ok.one _ (.inl ⟨i,h,rfl⟩),fun i h => ok.zero _ (.inl ⟨i,h,rfl⟩)⟩

theorem Program.start (ok : P.net.Accept (pin yes) w) (tr : P.Trace z f)
    {v k} (h : P.init v k) : Seen w f v := by
  intro l
  rw [tr.init v k h]
  by_cases hl : l = k
  · subst l
    exact (ok.one _ (.inr ⟨v,k,h,rfl⟩)).trans (decide_eq_true rfl).symm
  · exact (ok.zero _ (.inr (.inr ⟨v,l,k,h,hl,rfl⟩))).trans (decide_eq_false hl).symm

theorem Program.load (ok : P.net.Accept (pin yes) w) (tr : P.Trace (w ∘ pin) f) {v}
    (h : ∀ k, ∃ i, P.input v k i) : Seen w f v := by
  intro k
  obtain ⟨i,hi⟩ := h k
  exact (ok.copy _ _ (.inr (.inl ⟨v,k,i,hi,rfl,rfl⟩))).trans (tr.input _ _ _ hi)

theorem Program.step (ok : P.net.Accept (pin yes) w) (tr : P.Trace z f) (r : R)
    (a : Seen w f (P.a r)) (b : Seen w f (P.b r)) : Seen w f (P.c r) := by
  intro m
  let k := f (P.a r)
  let l := f (P.b r)
  have h := ok.band _ _ _ (.inr (.inl ⟨r,k,l,rfl,rfl,rfl⟩))
  have used : w (hit r k l) = true := by rw [h,a,b];simp [k,l]
  have u := ok.band _ _ _ (.inr (.inr ⟨r,k,l,m,rfl,rfl,rfl⟩))
  rw [used,Bool.true_and] at u
  rw [tr.applyOp]
  split at u
  · next eq => rw [used] at u; exact u.symm.trans (decide_eq_true eq).symm
  · next ne =>
    rw [ok.zero none (.inr (.inl rfl))] at u
    exact u.symm.trans (decide_eq_false ne).symm

variable [Fintype I] [Fintype V] [Fintype K] [Fintype R]
  [DecidableEq I] [DecidableEq V] [DecidableEq R]
def Program.mask (b : Mask P.base)
    [∀ v k, Decidable (P.init v k)] [∀ v k i, Decidable (P.input v k i)]
    [DecidableRel P.equal] : Mask P.net := by
  letI : DecidableEq (Cell I V R K) := inferInstance
  letI := b.band
  letI := b.bnot
  letI := b.copy
  letI := b.one
  letI := b.zero
  constructor <;> intros <;> simp only [net] <;> infer_instance

#print axioms Program.supply
#print axioms Program.step
end FinalT2.GamePaper.Table
