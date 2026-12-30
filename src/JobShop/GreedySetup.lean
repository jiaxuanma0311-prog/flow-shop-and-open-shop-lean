import JobShop.GreedyColor
import JobShop.AssignCost

/-! The three finite scans use the same incidence copies, candidate digits,
and comparison strings as the scheduling reduction. The initial lists are
all zero. Each scan keeps the first permissible entry in its enumeration. -/
namespace JS.Greedy
open Finset JS.Assign JS.BoolSys JS.Asympt
open scoped Classical
noncomputable section

variable {V E : Type} {φ : E → Clause V} {Δ m g d : ℕ}
variable [Fintype E] [Fintype V] [NeZero g] {A : ℝ}

def lists (φ : E → Clause V) (Δ d : ℕ) (hg : ∃ t, g = 1 + t * m.factorial) :
    Allocation m g d φ :=
  fun c => (runCopy (Fintype.card E) (deg Δ) reads relR relB
    (delegates hg (lhs c) (rhsGroup c) (apart c))
    (fun _ : Row φ ⊕ Bit φ => fun _ : Fin d => (0 : ZMod g))).f

private theorem change_filter {α : Type} {q : α → Prop} {i j : DecidablePred q}
    {s : Finset α} {D : ℕ} (h : (@Finset.filter α q i s).card ≤ D) :
    (@Finset.filter α q j s).card ≤ D := by
  rw [Subsingleton.elim j i]
  exact h

set_option maxHeartbeats 500000 in
theorem lists_ok (hg : ∃ t, g = 1 + t * m.factorial)
    (ho : OccBound φ Δ)
    (hm : 2 * deg Δ * (g ^ d)^6 ≤ Fintype.card E)
    (hl : Limit (deg Δ) m d ≤ g) :
    BalancedCopies (lists φ Δ d hg) Δ ∧ ConflictFree (lists φ Δ d hg) hg := by
  have hb : ∀ b, (univ.filter (relB (φ := φ) b)).card ≤ deg Δ := by
    intro b
    exact (relB_degree b).trans (by unfold deg; omega)
  have data := fun c : Copy m =>
    runCopy_correct reads relR relB (delegates hg (lhs c) (rhsGroup c) (apart c))
      (deg_pos Δ) (card_rows φ) (fun r => (mem_Icc.mp (reads_card r)).2)
      (fun b => change_filter ((bit_degree ho b).trans (by unfold deg; omega)))
      relR_symm relB_symm (relR_degree ho) hb (d := d)
      (by simpa [ZMod.card] using hm) (by simpa [ZMod.card] using hl)
      (fun _ => fun _ => 0)
  exact ⟨fun c => (data c).1, fun c => (data c).2.1, fun c => (data c).2.2⟩

private theorem scan_gap {B M : ℕ} (Q : Meeting g → Type) [∀ s, Fintype (Q s)]
    (m : ℕ) (hd : 0 < d) (h : g^(12*d) ≤ M)
    (hQ : ∀ s, Fintype.card (Q s) * g^2 ≤ B*M)
    (hA : 1 ≤ A) (hl : 2*(tagBase m B : ℝ)*A*Real.exp 1^2 < (g:ℝ)) :
    Fintype.card (Tag m g Q) *
      (nextPower ⌈A*g⌉₊ * depth M g).choose (depth M g) < (depth M g).factorial := by
  have hg := NeZero.pos g
  have hk := lt_of_lt_of_le (by positivity : 0 < g^2) (depth_lower hd hg h)
  apply Code.enough hk rfl (by positivity : (0:ℝ) ≤ tagBase m B) _
    (code_gap hd hg h hA (by positivity) hl)
  exact_mod_cast tag_count Q m hd h hQ

theorem codes_valid (f : Allocation m g d φ) (hd : 0 < d)
    (bal : BalancedCopies f Δ) (h : g^(12*d) ≤ Fintype.card E)
    (hA : 1 ≤ A)
    (hl : 2*(tagBase m (queryFactor (deg Δ) m d) : ℝ)*A*Real.exp 1^2 < (g:ℝ)) :
    let k := depth (Fintype.card E) g
    let code := (codes (Tag m g (Query f)) k (nextPower ⌈A*g⌉₊ * k)).table
    ∀ x y, x ≠ y → Code.Apart k (code x) (code y) := by
  exact codes_ok (scan_gap (Query f) m hd h (fun s => queries f (deg_pos Δ) bal s) hA hl)

structure Data (φ : E → Clause V) [Fintype E] (Δ m g d : ℕ) (A : ℝ) where
  f : Allocation m g d φ
  pos : Position (Copy m) V E (positionsCount Δ m d (Fintype.card E) g)
  code : Tag m g (Query f) → Code.OrderOf (nextPower ⌈A*g⌉₊ * depth (Fintype.card E) g)

def build (φ : E → Clause V) (Δ d : ℕ) (A : ℝ) (hg : ∃ t, g = 1 + t * m.factorial) :
    Data φ Δ m g d A :=
  let f := lists φ Δ d hg
  let k := depth (Fintype.card E) g
  ⟨f, digits f Δ hg, (codes (Tag m g (Query f)) k (nextPower ⌈A*g⌉₊ * k)).table⟩

set_option maxHeartbeats 1000000 in
theorem setup (hd : 0 < d) (hE : 0 < Fintype.card E)
    (ho : OccBound φ Δ) (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (hA : 1 ≤ A) (large : cutoff m d Δ A ≤ Fintype.card E)
    (gridEq : g = gridSize m d (Fintype.card E))
    (hg : ∃ t, g = 1 + t * m.factorial) :
    let M := Fintype.card E
    let p := ncolors (deg Δ) m d M g
    let q := nextPower ⌈A*g⌉₊ * depth M g
    let b := build φ Δ d A hg
    (p+p)*g ≤ digitsBound (deg Δ) m d * M ∧
    (q:ℝ) ≤ 4*A*((M:ℝ)/g) ∧
    BalancedCopies b.f Δ ∧ ConflictFree b.f hg ∧ Colored b.f b.pos ∧ Earlier b.pos ∧
    (∀ s, Fintype.card (Query b.f s) * g^2 ≤ queryFactor (deg Δ) m d * M) ∧
    (∀ x y, x ≠ y → Code.Apart (depth M g) (b.code x) (b.code y)) := by
  have params := parameters hd hE hA large
  dsimp only at params
  rw [← gridEq] at params
  obtain ⟨_,_,hl,hm,hpow,hgap,hq⟩ := params
  obtain ⟨hb,hf⟩ := lists_ok hg ho hm hl
  obtain ⟨hc,he⟩ := digits_ok (lists φ Δ d hg) hg ho cover hb
  have hgm := (Nat.le_self_pow (by omega : 12*d ≠ 0) g).trans hpow
  exact ⟨digits_bound hgm,hq,hb,hf,hc,he,
    fun s => queries (lists φ Δ d hg) (deg_pos Δ) hb s,
    codes_valid (lists φ Δ d hg) hd hb hpow hA hgap⟩

end
end JS.Greedy
