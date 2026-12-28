import JointPositions
import Projection
namespace FlowShop.CurrentPaths.Joint
open Finset Real
noncomputable section
variable {X Z : Type} {T : ℕ} {s : ℝ}

theorem Law.interchange (p : Law X) (A : Finset Z) (f : Z → X → ℝ) :
    ∑ z ∈ A, p.E (f z) = p.E (fun i => ∑ z ∈ A, f z i) := by
  simp only [Law.E,mul_sum]
  rw [sum_comm]

theorem Trace.interchange (u : Trace X T) (A : Finset Z) (f : Z → Tick X T → ℝ) :
    ∑ z ∈ A, u.count (f z) = u.count (fun i => ∑ z ∈ A, f z i) := by
  unfold count
  induction u.book with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

namespace Records
open Forest Trace


/-- Z can encode the bit positions in any finite labelling. The missing
mass at each position is sent to the absorbing time, not redistributed. -/
structure Sample (Z : Type) (T : ℕ) where
  cfg : Config
  block : ℕ → Bool
  j : ℕ
  d : ℕ
  k : ℕ
  step : Word → Clock T → Clock T
  adv : ∀ x t, t ≤ step x t
  start : Clock T
  label : Word → Z

namespace Sample
variable (a : Sample Z T)
def poll := traverse (choose a.cfg a.block a.j a.d a.k []) a.step a.start
def S := cap a.cfg a.j
theorem sp : 0 < a.S := positive _ _
variable [DecidableEq Z]
def base (z : Z) := (uniform a.d []).E (fun x => if a.label x = z then 1 else 0)
def hits (z : Z) (t : Clock T) (e : Tick Word T) : ℝ :=
  if a.label e.x = z ∧ e.b = t then 1 else 0
def raw (z : Z) (t : Clock T) := a.poll.E (count (a.hits z t)) / a.S
def F (zt : Z × Clock T) := a.raw zt.1 zt.2 +
  if zt.2 = Fin.last (T+1) then a.base zt.1 - ∑ t, a.raw zt.1 t else 0

theorem budget (z : Z) : ∑ t, a.raw z t ≤ a.base z := by
  unfold raw
  simp only [div_eq_mul_inv,← sum_mul]
  rw [Law.interchange]
  simp only [Trace.interchange]
  have eq (e : Tick Word T) : (∑ t, a.hits z t e) = if a.label e.x = z then 1 else 0 := by
    by_cases h : a.label e.x = z <;> simp [hits,h]
  simp only [eq]
  rw [← div_eq_mul_inv,div_le_iff₀ a.sp,mul_comm]
  exact measure a.cfg a.block a.step (fun x => if a.label x = z then 1 else 0)
    (by intro; dsimp only; split <;> norm_num) _ _ _ _ _

theorem nn (zt : Z × Clock T) : 0 ≤ a.F zt := by
  apply add_nonneg
  · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (a.poll.nn i)
      (count_nn _ (fun e => by unfold hits; split <;> norm_num))) a.sp.le
  · split
    · exact sub_nonneg.mpr (a.budget _)
    · exact le_rfl

theorem marginal (z : Z) : ∑ t, a.F (z,t) = a.base z := by
  simp [F,sum_add_distrib]
variable [Fintype Z]
theorem total : ∑ p, a.F p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [marginal,base,Law.interchange]
  simp

def finite (Z : Type) [Fintype Z] (T : ℕ) :=
  univ.filter (fun p : Z × Clock T => p.2.val < T+1)

theorem finite_eq : ∑ p ∈ finite Z T, a.F p = a.poll.E Trace.surviving / a.S := by
  have h : ∀ p ∈ finite Z T, a.F p = a.raw p.1 p.2 := by
    intro p hp
    have v := (mem_filter.mp hp).2
    have n : p.2 ≠ Fin.last (T+1) := fun e => by rw [e] at v; exact lt_irrefl _ v
    simp [F,n]
  rw [sum_congr rfl h]
  unfold raw
  simp only [div_eq_mul_inv,← sum_mul]
  rw [Law.interchange]
  simp only [Trace.interchange]
  have eq (e : Tick Word T) :
      ∑ z ∈ finite Z T, a.hits z.1 z.2 e = readAt e := by
    have b (z : Z × Clock T) : a.hits z.1 z.2 e =
        if (a.label e.x,e.b) = z then 1 else 0 := by simp [hits,Prod.ext_iff]
    simp [b,finite,readAt]
  simp only [eq]
  rfl

theorem finite_mass {δ : ℝ} (dp : 0 < δ) (small : a.cfg.η ≤ δ^2/2)
    (err : tail a.d (a.j+a.k)+a.d*δ ≤ 1/60)
    (pass : 9/20 ≤ a.poll.E done) :
    1/20 ≤ ∑ p ∈ finite Z T, a.F p := by
  rw [a.finite_eq]
  exact claimA2 _ _ _ _ _ a.step a.adv a.start dp small err pass

omit [Fintype Z] in
theorem support (table : Z → Clock T → Prop)
    (allowed : ∀ x u, (a.step x u).val < T+1 → table (a.label x) (a.step x u))
    (p : Z × Clock T) (pos : 0 < a.F p) (fin : p.2.val < T+1) : table p.1 p.2 := by
  by_contra h
  have n : p.2 ≠ Fin.last (T+1) := fun e => by rw [e] at fin; exact lt_irrefl _ fin
  have none (z : a.poll.Ω) : count (a.hits p.1 p.2) (a.poll.read z) = 0 := by
    have law : Valid a.step a.start (a.poll.read z) := valid a.adv _ a.start z
    have e : (a.poll.read z).book.map (a.hits p.1 p.2) =
        (a.poll.read z).book.map (fun _ => (0:ℝ)) := by
      apply List.map_congr_left
      intro i hi
      apply if_neg
      rintro ⟨r,q⟩
      have he := (law.tick i hi).2.1.symm.trans q
      apply h
      rw [← r,← he]
      exact allowed _ _ (by rwa [he])
    simp [count,e]
  simp [F,n,raw,Law.E,none] at pos
end Sample
end Records
end
end FlowShop.CurrentPaths.Joint

