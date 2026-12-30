import RouteMass
namespace SharpFlow
open FlowShop.Compose Finset
open scoped Classical
noncomputable section
namespace Window
variable {m n P J T C : ℕ} {s : Grid} {a : Window J T} {r : Routes m n P}
variable {Ω : Type} [Fintype Ω]
/-- Frozen §3.4, Γ = pPV/(48d). T = 2DΓ in the integer grid.
    A level is charged when at least seven eighths of seeds pass. -/
theorem active_eighteen (u : OnSchedule a r s C) (path : ∀ e, Ω → Fin (lengthAt P e) → ℕ)
    (A : Finset ℕ) {p d : ℕ} (hj : 0 < J) (hp : 0 < p) (ratio : p ≤ d)
    (scale : 24*d*T ≤ p*P*(u.D*volume m n P))
    (levels : ∀ e ∈ A, e < P)
    (bound : ∀ e ∈ A, PathBound (path e) p d J P)
    (inc : ∀ e ∈ A, ∀ w, StrictMono (path e w))
    (pass : ∀ e ∈ A, 7*Fintype.card Ω ≤ 8*(univ.filter (fun w =>
      a.Pass r (path e w) (stepAt m n u.D e))).card) :
    18*A.card ≤ P := by
  let V := u.D * volume m n P
  let width := stepAt m n u.D
  have vd : 0 < V := Nat.mul_pos u.posD (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  have demand : ∀ w ∈ A.image width, p*J*V ≤ d*(a.table w).card*w := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    have len : lengthAt P e * width e = V := volume_id (levels e he) m n u.D
    have widthPos : 0 < width e := Nat.pos_of_ne_zero (fun eq => by
      rw [eq,mul_zero] at len; omega)
    have fit : T ≤ lengthAt P e*P*width e := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 24*d)
      calc
        _ ≤ p*P*V := scale
        _ ≤ 24*d*P*V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by rw [← len]; ring
    have shape (z) (hz : z ∈ a.table (width e)) :
        z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ lengthAt P e*P := by
      obtain ⟨a1,a2,a3⟩ := table_shape hz
      exact ⟨a1,a2,a3.trans (by
        simpa only [Nat.mul_div_cancel _ widthPos] using (show T/width e ≤ lengthAt P e*P*width e/width e from
          Nat.div_le_div_right fit))⟩
    have sub : univ.filter (fun w => a.Pass r (path e w) (width e)) ⊆
        univ.filter (fun w => Reads (path e w) (a.table (width e))) := by
      intro w hz
      exact mem_filter.mpr ⟨mem_univ _,reads_of_pass u (inc e he w) (mem_filter.mp hz).2⟩
    have c := bound e he _ shape ((pass e he).trans (Nat.mul_le_mul_left _ (card_le_card sub)))
    rw [← len, ← mul_assoc]
    exact Nat.mul_le_mul_right _ c
  have paid := a.capacity (A.image width) demand
  rw [card_image_of_injective _ (step_inj m n u.posD)] at paid
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hp hj) vd)
  calc
    _ = 6 * (A.card*(3*(p*J*V))) := by ring
    _ ≤ 6 * (d*(J*(4*T))) := Nat.mul_le_mul_left _ paid
    _ = J*(24*d*T) := by ring
    _ ≤ J*(p*P*V) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring
end Window
end
end SharpFlow

namespace SharpFlow.Choices
open Finset Window FlowShop.Compose FlowShop.Game
open scoped Classical
noncomputable section
variable {n P : ℕ} (a : Choices n P) (all : a.fullSpectrum)
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
  (path : ∀ e, Ω → Fin (lengthAt P e) → ℕ)
omit [Nonempty Ω] in
theorem eighteen_bound {s : Grid} {C p d : ℕ}
    (run : Schedule (a.routes all).matrix s a.count n C)
    (hj : 0 < a.J) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < P → PathBound (path e) p d a.J P)
    (inc : ∀ e, e < P → ∀ w, StrictMono (path e w)) (l b : ℕ) :
    18*(a.active all path s l (48*d) b (p*P*volume a.count n P)).card ≤ P := by
  let D := 48*d
  have hd : 0 < D := by unfold D; omega
  let L := p*P*volume a.count n P
  let u := (a.slice all s l D b L hd).onSchedule run
  let A := a.active all path s l D b L
  have he (e) (h : e ∈ A) : e < P := mem_range.mp (mem_filter.mp h).1
  refine active_eighteen u path A hj hp ratio ?_ he (fun e h => bound e (he e h))
    (fun e h => inc e (he e h)) ?_
  · change 24*d*(2*L) ≤ p*P*(D*volume a.count n P)
    unfold D L
    exact le_of_eq (by ring)
  · intro e h
    refine le_trans (mem_filter.mp h).2 (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,a.slot_pass all path hd (mem_filter.mp hw).2⟩


/-- Per-window pass probability under uniform level and independent seed.
    The pass predicate here allows any witness with the identical path,
    thereby also covering distinct seeds that generate the same path. -/
theorem lemma5_integral [Fact P.Prime] {s : Grid} {C p d : ℕ}
    (run : Schedule (a.routes all).matrix s a.count n C)
    (hj : 0 < a.J) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < P → PathBound (path e) p d a.J P)
    (inc : ∀ e, e < P → ∀ w, StrictMono (path e w)) (l b : ℕ) :
    avg (fun x : ZMod P => avg (fun w => ind (a.passes all path s l
      (48*d) b (p*P*volume a.count n P) (-x).val w))) ≤ 8/9 := by
  let M := P / 18
  let L := p*P*volume a.count n P
  let A := a.active all path s
  have few (l b) : (A l (48*d) b L).card ≤ M :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 18)).mpr (by
      rw [Nat.mul_comm]; exact a.eighteen_bound all path run hj hp ratio bound inc l b)
  have h (l b : ℕ) := exists_subsuperset_card_eq (s:=A l (48*d) b L)
    (t:=range P) (filter_subset _ _) (few l b) (by rw [card_range]; unfold M; omega)
  let u : Cover a all path s (48*d) M L :=
    ⟨fun l b => (h l b).choose,fun l b => (h l b).choose_spec.1,
      fun l b => (h l b).choose_spec.2.1,fun l b => (h l b).choose_spec.2.2⟩
  refine le_trans (b:=avg (fun x : ZMod P => 7/8 + u.bit l b (-x).val/8))
    (avg_mono fun x => u.one l b _ (ZMod.val_lt _)) ?_
  have pos : (0:ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have q : 18 * (M:ℝ) ≤ P := by exact_mod_cast (show 18*M ≤ P by unfold M; omega)
  have m : (M:ℝ)/P ≤ 1/18 := (div_le_iff₀ pos).mpr (by linarith)
  simp only [div_eq_mul_inv,avg_add,avg_const,avg_right]
  have hmean := u.mean l b
  rw [hmean]
  linarith
end
end SharpFlow.Choices
