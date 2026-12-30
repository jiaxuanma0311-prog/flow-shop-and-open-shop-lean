import RouteWalk
import GameShift

namespace SharpFlow
open Finset FlowShop FlowShop.Compose FlowShop.Game
open scoped Classical
noncomputable section
namespace Choices
variable {n P : ℕ} (a : Choices n P) (all : a.fullSpectrum)
  {Ω : Type} [Fintype Ω] (path : ∀ e, Ω → Fin (Window.lengthAt P e) → ℕ)
  {s : Grid} {D p d M C L : ℕ}

/-- Padding is chosen separately at each subline and each time interval. -/
structure Cover (a : Choices n P) (all : a.fullSpectrum)
    (path : ∀ e, Ω → Fin (Window.lengthAt P e) → ℕ)
    (s : Grid) (D M L : ℕ) where
  levels : ℕ → ℕ → Finset ℕ
  includes : ∀ l b, a.active all path s l D b L ⊆ levels l b
  valid : ∀ l b, levels l b ⊆ range P
  size : ∀ l b, (levels l b).card = M

theorem padding
    (run : Schedule (a.routes all).matrix s a.count n C)
    (hj : 0 < a.J) (hp : 0 < p) (ratio : p ≤ d) (budget : M ≤ P)
    (bound : ∀ e, e < P → Window.PathBound (path e) p d a.J P)
    (inc : ∀ e, e < P → ∀ w, StrictMono (path e w)) :
    Nonempty (Cover a all path s (4*d) M (p*M*volume a.count n P)) := by
  let A := a.active all path s
  have h (l b : ℕ) := exists_subsuperset_card_eq (s:=A l (4*d) b (p*M*volume a.count n P))
    (t:=range P) (filter_subset _ _)
    (a.capacity all path run hj hp ratio budget bound inc l b) (by simpa)
  exact ⟨⟨fun l b => (h l b).choose,fun l b => (h l b).choose_spec.1,
    fun l b => (h l b).choose_spec.2.1,fun l b => (h l b).choose_spec.2.2⟩⟩

namespace Cover
variable {a all path} (u : Cover a all path s D M L)
variable [Fact P.Prime]

def bit (l b e : ℕ) := ind (e ∈ u.levels l b)
omit [Fact P.Prime] in
theorem binary (l b e) : u.bit l b e ^ 2 = u.bit l b e := by
  unfold bit ind
  split <;> norm_num

theorem mean (l b) : avg (fun x : ZMod P => u.bit l b (-x).val) = (M:ℝ)/P := by
  have h : (univ.filter fun x : ZMod P => (-x).val ∈ u.levels l b) =
      (u.levels l b).image (fun e : ℕ => -(e : ZMod P)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro e
      exact ⟨_,e,by simp⟩
    · rintro ⟨e,he,rfl⟩
      rw [neg_neg,ZMod.val_natCast_of_lt (mem_range.mp (u.valid _ _ he))]
      exact he
  have inj : Set.InjOn (fun e : ℕ => -(e : ZMod P)) ↑(u.levels l b) := by
    intro i hi j hj eq
    have z := congrArg ZMod.val (neg_injective eq)
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (u.valid _ _ hi)),
      ZMod.val_natCast_of_lt (mem_range.mp (u.valid _ _ hj))] using z
  have bi (x : ZMod P) : u.bit l b (-x).val = if (-x).val ∈ u.levels l b then 1 else 0 := by
    by_cases h : (-x).val ∈ u.levels l b <;> simp [bit,ind,h]
  simp only [avg,bi,cardR,ZMod.card,sum_boole]
  rw [h,card_image_iff.mpr inj,u.size]

variable [Nonempty Ω]
omit [Fact P.Prime] in
theorem one (l b e) (he : e < P) :
    avg (fun w => ind (a.passes all path s l D b L e w)) ≤ 7/8 + u.bit l b e/8 := by
  unfold bit
  by_cases h : e ∈ u.levels l b
  · rw [show ind (e ∈ u.levels l b) = 1 by simp [ind,h],show (7:ℝ)/8+1/8=1 by norm_num]
    exact le_trans (avg_mono (fun _ => ind_le _)) (avg_const _).le
  have notA : e ∉ a.active all path s l D b L := fun x => h (u.includes _ _ x)
  have low : 8*(univ.filter (a.passes all path s l D b L e)).card < 7*Fintype.card Ω :=
    lt_of_not_ge (fun high => notA (mem_filter.mpr ⟨mem_range.mpr he,high⟩))
  rw [show ind (e ∈ u.levels l b) = 0 by simp [ind,h],zero_div,add_zero]
  simp only [avg,ind,sum_boole]
  rw [div_le_div_iff₀ (card_pos _) (by norm_num),mul_comm]
  unfold cardR
  exact_mod_cast low.le

variable {T A : Type} [Fintype T] [Nonempty T] [AddCommGroup T] [Fintype A] [DecidableEq A]
/-- The seed and letter may be reused elsewhere on the same walk.
    Only the marginal average of a single-letter test is evaluated. -/
theorem marginal (S : Submodule (ZMod P) (Row (ZMod P) A))
    (R : T →+ S) (onto : Function.Surjective R)
    (line : (A → ZMod P) → ℕ) (b : ℕ) (z : Seed (ZMod P) A) :
    let f := fun r : Seed (ZMod P) A => u.bit (line r.2) b (-r.1).val
    let sample := fun t => z + Slice.move S (R t)
    avg (fun tw : T × Ω => ind (a.passes all path s (line (sample tw.1).2) D b L
      (-(sample tw.1).1).val tw.2)) ≤ 7/8 + Slice.smooth (Slice.move S) f z / 8 := by
  intro f sample
  rw [avg_prod,avg_flip (fun w t => ind (a.passes all path s (line (sample t).2) D b L
      (-(sample t).1).val w))]
  refine le_trans (avg_mono (fun t => u.one (line (sample t).2) b _ (ZMod.val_lt _))) ?_
  change avg (fun t => 7/8 + f (sample t)/8) ≤ _
  simp only [div_eq_mul_inv,avg_add,avg_const,avg_right]
  have h := push_uniform R onto (fun w => f (z+Slice.move S w))
  exact le_of_eq (congrArg (fun v : ℝ => 7*8⁻¹ + v*8⁻¹) h)
end Cover
end Choices
end
end SharpFlow

