import BatchRows
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Fin

/-! The groups are chosen before the signs.  Order by start time,
    breaking ties by an arbitrary fixed enumeration. Stop after the
    first entry crossing the threshold, and clear the accumulator. -/
namespace FlowShop.Windows
open FlowShop.Batching Finset
noncomputable section

namespace Greedy
def scan (v : ℕ → ℕ) (T : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let q := scan v T n
    if T ≤ q.2 + v n then (q.1 + 1, 0) else (q.1,q.2 + v n)

def total (v : ℕ → ℕ) (T n a : ℕ) :=
  ∑ i ∈ range n, if (scan v T i).1 = a then v i else 0

variable {v : ℕ → ℕ} {T R : ℕ}

theorem scan_mono (v : ℕ → ℕ) (T : ℕ) : Monotone (fun n => (scan v T n).1) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp only
  rw [scan]
  split <;> simp

theorem residue (v : ℕ → ℕ) (ht : 0 < T) (n : ℕ) : (scan v T n).2 < T := by
  cases n with
  | zero => exact ht
  | succ n =>
    rw [scan]
    split
    · exact ht
    · exact lt_of_not_ge (by assumption)

theorem snapshot (ht : 0 < T) (bound : ∀ i, v i ≤ R) (n a : ℕ) :
    (a < (scan v T n).1 → T ≤ total v T n a ∧ total v T n a ≤ T+R) ∧
    (a = (scan v T n).1 → total v T n a = (scan v T n).2) ∧
    ((scan v T n).1 < a → total v T n a = 0) := by
  induction n with
  | zero => simp [scan,total]
  | succ n ih =>
    have prev := residue v ht n
    have next := bound n
    have eq : total v T (n+1) a = total v T n a +
        if (scan v T n).1 = a then v n else 0 := sum_range_succ _ _
    rw [eq,scan]
    split_ifs <;> omega

theorem cap (ht : 0 < T) (bound : ∀ i, v i ≤ R) (n a : ℕ) :
    total v T n a ≤ T+R := by
  have h := snapshot ht bound n a
  have k := residue v ht n
  omega

variable {I : Type} [Fintype I]

theorem sorted_exists (s : I → ℕ) :
    ∃ e : Fin (Fintype.card I) ≃ I, Monotone (fun i => s (e i)) := by
  let rank := Fintype.equivFin I
  let name := fun i => toLex (s i,rank i)
  have inj : Function.Injective name := by
    intro i j h
    exact rank.injective (congrArg Prod.snd (toLex.injective h))
  let f := Equiv.ofInjective name inj
  letI : Fintype (Set.range name) := Fintype.ofEquiv _ f
  let g := Fintype.orderIsoFinOfCardEq (Set.range name) (Fintype.card_congr f.symm)
  refine ⟨g.toEquiv.trans f.symm,?_⟩
  intro i j le
  have h : (g i).val ≤ (g j).val := (g.le_iff_le).mpr le
  have id (z : Set.range name) : name (f.symm z) = z.val :=
    congrArg Subtype.val (f.apply_symm_apply z)
  rw [← id (g i),← id (g j)] at h
  exact (Prod.Lex.le_iff'.mp h).1

def enumeration (s : I → ℕ) := (sorted_exists s).choose

def vector (w s : I → ℕ) (i : ℕ) :=
  if h : i < Fintype.card I then w (enumeration s ⟨i,h⟩) else 0

def label (w s : I → ℕ) (T : ℕ) (i : I) :=
  (scan (vector w s) T ((enumeration s).symm i).val).1

theorem vector_le {w : I → ℕ} (s : I → ℕ) (bound : ∀ i, w i ≤ R) :
    ∀ i, vector w s i ≤ R := by
  intro i
  unfold vector
  split
  · exact bound _
  · exact Nat.zero_le _

theorem ordered (w s : I → ℕ) (T : ℕ) (i j : I) (lt : s i < s j) :
    label w s T i ≤ label w s T j := by
  apply scan_mono
  by_contra! h
  have mono : Monotone (fun i => s (enumeration s i)) := (sorted_exists s).choose_spec
  have le := mono (show (enumeration s).symm j ≤ (enumeration s).symm i from h.le)
  simp only [Equiv.apply_symm_apply] at le
  exact (not_le_of_gt lt) le

theorem read (w s : I → ℕ) (T a : ℕ) :
    ∑ i ∈ fiber (label w s T) a, w i = total (vector w s) T (Fintype.card I) a := by
  rw [fiber,sum_filter,total,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (enumeration s).symm
  intro i
  simp [label,vector]

theorem row_bound {w : I → ℕ} (s : I → ℕ) (ht : 0 < T)
    (bound : ∀ i, w i ≤ R) (a : ℕ) :
    ∑ i ∈ fiber (label w s T) a, w i ≤ T+R := by
  rw [read]
  exact cap ht (vector_le s bound) _ _

theorem full {w : I → ℕ} (s : I → ℕ) (ht : 0 < T) (bound : ∀ i, w i ≤ R)
    (i k : I) (lt : label w s T i < label w s T k) :
    T ≤ ∑ j ∈ fiber (label w s T) (label w s T i), w j := by
  rw [read]
  have upper : label w s T k ≤ (scan (vector w s) T (Fintype.card I)).1 :=
    scan_mono _ _ ((enumeration s).symm k).isLt.le
  exact ((snapshot ht (vector_le s bound) _ _).1 (lt.trans_le upper)).1

end Greedy

variable {I : Type} [Fintype I] {R d : ℕ} {w s : I → ℕ} {σ : I → Bool}

/-- The input coefficient at i is w i / R.  The matrix construction
    attaches the same weight to each member of a row. -/
def greedy (w s : I → ℕ) (d R : ℕ) := Greedy.label w s (threshold d * R)

def discrepancy (w s : I → ℕ) (σ : I → Bool) (d R a : ℕ) :=
  let value := fun b => ∑ i ∈ fiber (greedy w s d R) a, side w σ b i
  ((value true:ℚ) - value false) / (2*(d:ℚ)^2*2^((d+1)/2)*R)

theorem sign_nat {p n : ℕ} (hd : 0 < d) (hr : 0 < R)
    (li : ((p:ℚ)-n) / (2*(d:ℚ)^2*2^((d+1)/2)*R) ≤ 99) :
    d^2*p ≤ d^2*n + threshold d*R := by
  have e := (div_le_iff₀ (by positivity)).mp li
  have h : p ≤ n + 99 * (2*d^2*2^((d+1)/2)*R) := by
    exact_mod_cast (show (p:ℚ) ≤ n + 99 * (2*(d:ℚ)^2*2^((d+1)/2)*R) by linarith)
  apply (Nat.mul_le_mul_left (d^2) h).trans_eq
  unfold threshold
  ring

theorem greedy_rows (hd : 0 < d) (hr : 0 < R) (bound : ∀ i, w i ≤ R)
    (li : ∀ a, |discrepancy w s σ d R a| ≤ 99) : Rows w s (greedy w s d R) σ d R := by
  have h : 0 < threshold d*R := by unfold threshold; positivity
  refine ⟨Greedy.ordered w s _, ?_, Greedy.full s h bound, ?_⟩
  · intro a
    rw [Nat.succ_mul]
    exact Greedy.row_bound s h bound a
  · intro a b
    apply sign_nat hd hr
    cases b
    · rw [← neg_sub ((_:ℕ):ℚ),neg_div]
      exact neg_le.mp (abs_le.mp (li a)).1
    · exact (abs_le.mp (li a)).2

/-- The only load-balancing input required here is the per-row
    discrepancy supplied by the signing step.  Neither the starting
    order, the number of groups, nor the window covering properties
    are hypotheses. -/
theorem greedy_batch {k H : ℕ} (hk : k ≤ H) (w : I → ℕ) (hr : 0 < R)
    (bound : ∀ i, w i ≤ R) (s : ℕ → I → ℕ) (σ : ℕ → I → Bool)
    (capacity : 2^k * (∑ i, w i) ≤ 2^H * R)
    (shifts : ∀ j, j < H → ∀ i, s j i = s (j+1) i + if σ (j+1) i then 2^j else 0)
    (li : ∀ j, k < j → j ≤ H → ∀ a, |discrepancy w (s j) (σ j) (j-k) R a| ≤ 99)
    (z : ℕ) : batch w (s 0) (2^k) z ≤ (8*(G+1))*R :=
  dyadic_batch hk w R s σ (fun j => greedy w (s j) (j-k) R) capacity shifts
    (fun j lo hi => greedy_rows (by omega) hr bound (li j lo hi)) z

end
end FlowShop.Windows
