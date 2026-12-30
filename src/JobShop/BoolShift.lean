import JobShop.BoolLocal

/-! Local parity reads versus global consistent answers.
    Copy labels are explicit: a job can play different roles in different copies. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
variable {V E C : Type} {φ : E → Clause V} {p B : ℕ}

abbrev Position (C V E : Type) (p : ℕ) := C → V ⊕ E → Fin p

def Earlier (pos : Position C V E p) : Prop :=
  ∀ c v e, pos c (.inl v) < pos c (.inr e)

variable (pos : Position C V E p) (z : V → F)

def parity (x : Digits p B) (i : Fin p) : F := (x i).val

def localBits (c : C) (y : Digits p B) (b : Bit φ) : F :=
  parity y (pos c (obj b))

def shareOffset (u : V × Bool) : F := if u.2 then z u.1 else 0

def globalShares (c : C) (x : Digits p B) (u : V × Bool) : F :=
  parity x (pos c (.inl u.1)) + shareOffset z u

theorem global_decode (c : C) (x : Digits p B) :
    Clause.decode (globalShares pos z c x) = z := by
  funext v
  simp [Clause.decode, globalShares, shareOffset, ← add_assoc, CharTwo.add_self_eq_zero]

def globalBits (φ : E → Clause V) (c : C) (x : Digits p B) : Bit φ → F :=
  complete φ (globalShares pos z c x) (fun e => parity x (pos c (.inr e)))

theorem global_sat (yes : ∀ e, (φ e).holds z) (c : C) (x : Digits p B) (r : Row φ) :
    sat r (globalBits pos z φ c x) := by
  apply complete_sat
  rw [global_decode]
  exact yes _

def offset (c : C) (x : Digits p B) : Bit φ → F
  | .inl u => shareOffset z u
  | .inr r => ∑ t ∈ Iio r.2, (φ r.1).term (globalShares pos z c x) t

theorem global_eq (c : C) (x : Digits p B) (b : Bit φ) :
    globalBits pos z φ c x b = parity x (pos c (obj b)) + offset pos z c x b := by
  cases b <;> rfl

theorem offset_earlier (he : Earlier pos) (c : C) (b : Bit φ)
    (x w : Digits p B) (h : ∀ i < pos c (obj b), x i = w i) :
    offset pos z c x b = offset pos z c w b := by
  cases b with
  | inl u => rfl
  | inr r =>
    have hh : globalShares pos z c x = globalShares pos z c w := by
      funext u
      unfold globalShares parity
      rw [h _ (he c u.1 r.1)]
    simp only [offset, hh]

/-- These are direct bit requests, including the inputs to a tuple,
    but excluding its computed output. -/
abbrev Requests (C : Type) (φ : E → Clause V) := C → Bit φ → Prop

def UniquePos (need : Requests C φ) : Prop :=
  ∀ c b c' b', need c b → need c' b' → pos c (obj b) = pos c' (obj b') → c = c' ∧ b = b'

def atPos (need : Requests C φ) (i : Fin p) (a : C × Bit φ) : Prop :=
  need a.1 a.2 ∧ pos a.1 (obj a.2) = i

def shifts (need : Requests C φ) (B : ℕ) : Shift p B :=
  fun i x => if h : ∃ a, atPos pos need i a then
    offset pos z h.choose.1 x h.choose.2 else 0

theorem shifts_triangular (he : Earlier pos) (need : Requests C φ) (B : ℕ) :
    Triangular (shifts pos z need B) := by
  intro i x w h
  unfold shifts
  split
  · next hh =>
    apply offset_earlier pos z he
    rw [hh.choose_spec.2]
    exact h
  · rfl

theorem shifts_at {need : Requests C φ} (hu : UniquePos pos need)
    {c : C} {b : Bit φ} (hb : need c b) (x : Digits p (B+1)) :
    shifts pos z need B (pos c (obj b)) x = offset pos z c x b := by
  have h : ∃ a, atPos pos need (pos c (obj b)) a := ⟨(c,b),hb,rfl⟩
  rw [shifts, dif_pos h]
  obtain ⟨h₁,h₂⟩ := hu _ _ _ _ h.choose_spec.1 hb h.choose_spec.2
  rw [h₁, h₂]

theorem sync_bit {need : Requests C φ} (hu : UniquePos pos need)
    {c : C} {b : Bit φ} (hb : need c b) {y : Digits p B} {x : Digits p (B+1)}
    (hx : Occurs (shifts pos z need B) y x) :
    localBits pos c y b = globalBits pos z φ c x b := by
  rw [global_eq, ← shifts_at pos z hu hb x]
  exact occurs_parity hx _

theorem sync_tuple {need : Requests C φ} (hu : UniquePos pos need)
    (yes : ∀ e, (φ e).holds z) {c : C} {r : Row φ}
    (hr : ∀ b ∈ direct r, need c b) {y : Digits p B} {x : Digits p (B+1)}
    (hx : Occurs (shifts pos z need B) y x) (b : Bit φ) (hb : b ∈ reads r) :
    tuple r (localBits pos c y) b = globalBits pos z φ c x b :=
  tuple_matches r (global_sat pos z yes c x r)
    (fun u hu' => sync_bit pos z hu (hr u hu') hx) b hb

end
end JS.BoolSys

