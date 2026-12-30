import JobShop.BoolMeeting
import JobShop.Dense
import JobShop.Equal

/-! Instantiation of allocation and dense agreement with
    the recurrence system and the meeting answers. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
open JS.Assign
variable {V E : Type} {φ : E → Clause V} {p B m g d Δ : ℕ}
variable [Fintype E] [Fintype V] [NeZero g]

def deg (Δ : ℕ) : ℕ := 5 * ((Δ + 1) * 27)
theorem deg_pos (Δ : ℕ) : 0 < deg Δ := by unfold deg; positivity

def BalancedCopies (f : Allocation m g d φ) (Δ : ℕ) : Prop :=
  ∀ c, Balanced (Fintype.card E) (8 * deg Δ)
    (fun r => f c (.inl r) :: (order reads r).map (fun b => f c (.inr b)))

private theorem card_change {α : Type} {q : α → Prop} {i j : DecidablePred q}
    {s : Finset α} {D : ℕ} (h : (@Finset.filter α q i s).card ≤ D) :
    (@Finset.filter α q j s).card ≤ D := by
  rw [Subsingleton.elim j i]
  exact h

set_option maxHeartbeats 350000 in
theorem allocateCopies (hg : ∃ t, g = 1 + t * m.factorial)
    (ho : OccBound φ Δ)
    (hm : 2 * deg Δ * (g ^ d)^6 ≤ Fintype.card E)
    (hl : Limit (deg Δ) m d ≤ g) :
    ∃ f : Allocation m g d φ, BalancedCopies f Δ ∧ ConflictFree f hg := by
  have hb : ∀ b, (univ.filter (relB (φ := φ) b)).card ≤ deg Δ := by
    intro b
    exact (relB_degree b).trans (by unfold deg; omega)
  have data := fun c : Copy m =>
    assign reads relR relB (delegates hg (lhs c) (rhsGroup c) (apart c))
      (deg_pos Δ) (card_rows φ) (fun r => (mem_Icc.mp (reads_card r)).2)
      (fun b => card_change ((bit_degree ho b).trans (by unfold deg; omega)))
      relR_symm relB_symm (relR_degree ho) hb (d := d)
      (by simpa [ZMod.card] using hm) (by simpa [ZMod.card] using hl)
  let f := fun c => (data c).choose
  exact ⟨f, fun c => (data c).choose_spec.1, fun c => (data c).choose_spec.2.1,
    fun c => (data c).choose_spec.2.2⟩

variable (f : Allocation m g d φ) (pos : Position (Copy m) V E p)
variable (pick : Job m g → Fin (B^p))

def Agree (i j : Fin m) (x y : ZMod g) : Prop :=
  ∃ s : Meeting g, job i s = x ∧ job j s = y ∧
    answer f pos s i (pick (i,x)) = answer f pos s j (pick (j,y))

omit [Fintype E] [Fintype V] [NeZero g] in
theorem agree_symm {i j : Fin m} {x y : ZMod g}
    (h : Agree f pos pick i j x y) : Agree f pos pick j i y x := by
  obtain ⟨s,hx,hy,he⟩ := h
  exact ⟨s,hy,hx,he.symm⟩

def neighbours (c : Copy m) (x : ZMod g) : Finset (ZMod g) :=
  univ.filter fun y => Agree f pos pick (lhs c) (rhsGroup c) x y

def left (c : Copy m) (r : Row φ) (x : ZMod g) : Bit φ → F :=
  tuple r (localBits pos c (vec p B (pick (lhs c, x))))

def right (c : Copy m) (b : Bit φ) (y : ZMod g) : F :=
  localBits pos c (vec p B (pick (rhsGroup c, y))) b

omit [Fintype E] [Fintype V] in
theorem compare (c : Copy m) (r : Row φ) (b : Bit φ)
    (hb : b ∈ reads r) (i t : Fin d)
    (h : f c (.inr b) i ∈ neighbours f pos pick c (f c (.inl r) t)) :
    left pos pick c r (f c (.inl r) t) b = right pos pick c b (f c (.inr b) i) := by
  obtain ⟨s,hx,hy,he⟩ := (mem_filter.mp h).2
  let u : Query f s := ⟨(c,r,b), hb, ⟨t,hx.symm⟩, ⟨i,hy.symm⟩⟩
  have hu := congrFun he u
  dsimp only [answer,u] at hu
  rw [if_pos rfl, if_neg (apart c)] at hu
  exact hu

def Gap (φ : E → Clause V) (γ : ℝ) : Prop :=
  ∀ z, γ * Fintype.card E ≤ ((univ.filter fun e => ¬(φ e).holds z).card : ℝ)

theorem lemma06 (c : Copy m) {θ γ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 0 < Fintype.card E)
    (hd : 5 * ((27 * (8*deg Δ) : ℕ) : ℝ)^6 * JS.Dense.failure (θ/2) d < γ)
    (hbal : BalancedCopies f Δ) (no : Gap φ γ) :
    (∑ x, ((neighbours f pos pick c x).card : ℝ)) < θ * g^2 := by
  have hmem (r : Row φ) (b : Bit φ) : b ∈ order reads r ↔ b ∈ reads r := by
    simp [order]
  have h := JS.Dense.lem06 (order reads) (fun r => f c (.inl r)) (fun b => f c (.inr b))
    (neighbours f pos pick c) sat (left pos pick c) (right pos pick c)
    hθ hθ1 hM (deg_pos Δ) hd
    (fun r => by rw [order_length]; exact reads_card _)
    (hbal c)
    (fun r _ _ h => sat_local r (fun b hb => h b ((hmem r b).mpr hb)))
    (fun _ _ => tuple_sat _ _)
    (fun r b hb => compare f pos pick c r b ((hmem r b).mp hb))
    (bad_rows_gap no)
  rwa [ZMod.card] at h

end
end JS.BoolSys

