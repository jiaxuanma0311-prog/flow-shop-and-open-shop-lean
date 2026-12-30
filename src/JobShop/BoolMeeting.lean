import JobShop.BoolCount
import JobShop.BoolShift
import JobShop.AssignRows

/-! All pairs of groups have disjoint copies. A coordinate of a meeting
    answer is indexed by its copy, recurrence and compared bit.
    Membership of a holder is existential, so repeated entries in a list
    cause neither redundant comparisons nor additional choices. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
open JS.Assign
variable {V E : Type} {φ : E → Clause V} {p B m g d : ℕ}

abbrev Copy (m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2}
def lhs (c : Copy m) := c.val.1
def rhsGroup (c : Copy m) := c.val.2
theorem apart (c : Copy m) : lhs c ≠ rhsGroup c := ne_of_lt c.property

abbrev Meeting (g : ℕ) := ZMod g × ZMod g
abbrev Job (m g : ℕ) := Fin m × ZMod g
abbrev Allocation (m g d : ℕ) (φ : E → Clause V) :=
  Copy m → Row φ ⊕ Bit φ → Word (ZMod g) d

variable (f : Allocation m g d φ)

def queried (s : Meeting g) (c : Copy m) (r : Row φ) (b : Bit φ) : Prop :=
  b ∈ reads r ∧ (∃ a, f c (.inl r) a = job (lhs c) s) ∧
    (∃ t, f c (.inr b) t = job (rhsGroup c) s)

abbrev Query (f : Allocation m g d φ) (s : Meeting g) :=
  {u : Copy m × Row φ × Bit φ // queried f s u.1 u.2.1 u.2.2}

def participant (s : Meeting g) (k : Fin m) : Job m g := (k, job k s)

def need (j : Job m g) (c : Copy m) (b : Bit φ) : Prop :=
  if lhs c = j.1 then ∃ r a, f c (.inl r) a = j.2 ∧ b ∈ direct r
  else ∃ s r, job j.1 s = j.2 ∧ queried f s c r b

def Supported (j : Job m g) (c : Copy m) (o : V ⊕ E) : Prop :=
  ∃ b, need f j c b ∧ obj b = o

def Colored (pos : Position (Copy m) V E p) : Prop :=
  ∀ j c o c' o', Supported f j c o → Supported f j c' o' →
    pos c o = pos c' o' → c = c' ∧ o = o'

variable [Fintype E] [NeZero g]
variable (hg : ∃ t, g = 1 + t * m.factorial)

def viewersOf (hg : ∃ t, g = 1 + t * m.factorial) (c : Copy m) :
    Row φ ⊕ Bit φ → Finset (ZMod g) :=
  audience reads (delegates hg (lhs c) (rhsGroup c) (apart c)) (f c)

def ConflictFree (hg : ∃ t, g = 1 + t * m.factorial) : Prop :=
  (∀ c r s, r ≠ s → relR r s →
    Disjoint (viewersOf f hg c (.inl r)) (viewersOf f hg c (.inl s))) ∧
  (∀ c b b', b ≠ b' → relB b b' →
    Disjoint (viewersOf f hg c (.inr b)) (viewersOf f hg c (.inr b')))

theorem needed_left {j : Job m g} {c : Copy m} {b : Bit φ}
    (hj : lhs c = j.1) (h : need f j c b) :
    ∃ r, b ∈ direct r ∧ j.2 ∈ viewersOf f hg c (.inl r) := by
  rw [need, if_pos hj] at h
  obtain ⟨r, a, ha, hb⟩ := h
  exact ⟨r, hb, ha ▸ direct_in reads _ (f c) (.inl r) a⟩

theorem needed_right {j : Job m g} {c : Copy m} {b : Bit φ}
    (hj : lhs c ≠ j.1) (h : need f j c b) :
    j.2 ∈ viewersOf f hg c (.inr b) := by
  rw [need, if_neg hj] at h
  obtain ⟨s, r, hs, hb, ⟨a, ha⟩, ⟨t, ht⟩⟩ := h
  rw [← hs]
  exact proxy_meeting hg (apart c) hj reads (f c) hb s ha ht

theorem unique_need (hf : ConflictFree f hg) {pos : Position (Copy m) V E p}
    (hp : Colored f pos) (j : Job m g) : UniquePos pos (need f j) := by
  intro c b c' b' hb hb' he
  obtain ⟨rfl, ho⟩ := hp j c (obj b) c' (obj b') ⟨b,hb,rfl⟩ ⟨b',hb',rfl⟩ he
  refine ⟨rfl, ?_⟩
  by_cases hj : lhs c = j.1
  · obtain ⟨r, hr, hu⟩ := needed_left f hg hj hb
    obtain ⟨s, hs, hv⟩ := needed_left f hg hj hb'
    have hrs : r = s := by
      by_contra hn
      exact disjoint_left.mp (hf.1 c r s hn
        ⟨b, direct_sub r hr, b', direct_sub s hs, ho⟩) hu hv
    subst s
    exact direct_inj r hr hs ho
  · by_contra hn
    exact disjoint_left.mp (hf.2 c b b' hn ho)
      (needed_right f hg hj hb) (needed_right f hg hj hb')

variable (pos : Position (Copy m) V E p)

def answer (s : Meeting g) (k : Fin m) (a : Fin (B^p)) (u : Query f s) : F :=
  let c := u.val.1
  let r := u.val.2.1
  let b := u.val.2.2
  let z := localBits (φ := φ) pos c (vec p B a)
  if lhs c = k then tuple r z b else z b

def common (z : V → F) (s : Meeting g) (t : Fin ((B+1)^p)) (u : Query f s) : F :=
  globalBits pos z φ u.val.1 (vec p (B+1) t) u.val.2.2

def rounds (z : V → F) (B : ℕ) (j : Job m g) : Fin (B^p) → Fin ((B+1)^p) :=
  roundOf (shifts pos z (need f j) B)

theorem match_answer (hf : ConflictFree f hg) (hc : Colored f pos) (he : Earlier pos)
    {z : V → F} (hy : ∀ e, (φ e).holds z) (s : Meeting g) (k : Fin m) (a : Fin (B^p)) :
    answer f pos s k a = common f pos z s (rounds f pos z B (participant s k) a) := by
  have hu := unique_need f hg hf hc (participant s k)
  have hx := roundOf_spec (shifts_triangular pos z he (need f (participant s k)) B) a
  funext u
  rcases u with ⟨⟨c,r,b⟩, hq⟩
  change queried f s c r b at hq
  dsimp only [answer,common,rounds]
  by_cases h : lhs c = k
  · rw [if_pos h]
    apply sync_tuple pos z hu hy _ hx b hq.1
    intro b' hb'
    rw [need, if_pos (show lhs c = (participant s k).1 from h)]
    obtain ⟨a', ha'⟩ := hq.2.1
    exact ⟨r, a', h ▸ ha', hb'⟩
  · rw [if_neg h]
    apply sync_bit pos z hu _ hx
    rw [need, if_neg (show lhs c ≠ (participant s k).1 from h)]
    exact ⟨s, r, rfl, hq⟩

theorem synchronize (hf : ConflictFree f hg) (hc : Colored f pos) (he : Earlier pos)
    {z : V → F} (hy : ∀ e, (φ e).holds z) (B : ℕ) :
    ∃ ρ : Job m g → Fin (B^p) → Fin ((B+1)^p),
      (∀ j, StrictMono (ρ j)) ∧
      ∀ s i j a b, ρ (participant s i) a = ρ (participant s j) b →
        answer f pos s i a = answer f pos s j b := by
  refine ⟨rounds f pos z B, fun j =>
    roundOf_strictMono (shifts_triangular pos z he (need f j) B), ?_⟩
  intro s i j a b h
  rw [match_answer f hg pos hf hc he hy, match_answer f hg pos hf hc he hy, h]

end
end JS.BoolSys

