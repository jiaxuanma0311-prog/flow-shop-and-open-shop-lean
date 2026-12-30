import JointPrefixError
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest
noncomputable section
variable {T : ℕ} {s : ℝ} {d : ℕ} {w : Word} {p : Law (Trace Word T)}

def prob (q : Law Word) (x : Word) := q.E (fun y => if y = x then 1 else 0)
def atoms (q : Law Word) := (univ.image q.read).filter fun x => 0 < prob q x
theorem pos_prob (q : Law Word) (x : Word) : 0 ≤ prob q x := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg (q.nn i)
  dsimp only
  split <;> norm_num

theorem eval_atom (q : Law Word) (f : Word → ℝ) :
    q.E f = ∑ x ∈ atoms q, prob q x * f x := by
  have eq : (∑ x ∈ atoms q, prob q x * f x) =
       ∑ x ∈ univ.image q.read, prob q x * f x := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have z : prob q i = 0 := le_antisymm
      (le_of_not_gt (fun y => h (mem_filter.mpr ⟨hi,y⟩))) (pos_prob q i)
    rw [z,zero_mul]
  rw [eq]
  simp only [prob,Law.E,Finset.sum_mul,mul_assoc]
  rw [sum_comm (s:=univ.image q.read)]
  apply sum_congr rfl
  intro i _
  simp

def select (x : Word) (t : Clock T) : Test T :=
  fun v a => if v = x ∧ a = t then 1 else 0
def kernel (p : Law (Trace Word T)) (s : ℝ) (d : ℕ) (w : Word) : Test T :=
  fun x t => wt p (select x t) / (s * prob (uniform d w) x)
theorem kernel_nn (sp : 0 < s) (x : Word) (t : Clock T) :
    0 ≤ kernel p s d w x t := by
  refine div_nonneg ?_ (mul_nonneg sp.le (pos_prob _ _))
  exact sum_nonneg fun i _ => mul_nonneg (p.nn _) (count_nn _
    (by intro j; unfold select; split <;> norm_num))

theorem wt_linear (p : Law (Trace Word T)) (f g : Test T) :
    wt p (fun x t => f x t + g x t) = wt p f + wt p g := by
  unfold wt
  rw [← Law.plus]
  congr 1
  funext r
  unfold count
  induction r.book with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih];ring

theorem wt_factor (p : Law (Trace Word T)) (f : Test T) (a : ℝ) :
    wt p (fun x t => a * f x t) = a * wt p f := by
  unfold wt
  rw [← Law.scale]
  congr 1
  funext r
  unfold count
  induction r.book with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem wt_sum {I : Type} (r : Finset I) (p : Law (Trace Word T)) (f : I → Test T) :
    wt p (fun x t => ∑ i ∈ r, f i x t) = ∑ i ∈ r, wt p (f i) := by
  unfold wt
  rw [Law.interchange]
  simp only [Trace.interchange]

theorem disintegrate (sp : 0 < s) (upp : Upper p s d w) (g : Test T) (gn : ∀ x t, 0 ≤ g x t) :
    s * gain (kernel p s d w) d w g = wt p g := by
  let V := atoms (uniform d w)
  let rest : Test T := fun x t => if x ∈ V then 0 else g x t
  have zero : wt p rest = 0 := by
    have nn (x t) : 0 ≤ rest x t := by unfold rest;split;exact le_rfl; exact gn _ _
    have eq := upp rest nn
    rw [eval_atom] at eq
    have z : ∑ x ∈ V, prob (uniform d w) x * ∑ t, rest x t = 0 := by
      exact sum_eq_zero (fun i hi => by simp [rest,hi])
    rw [z,mul_zero] at eq
    exact le_antisymm eq (sum_nonneg fun i _ => mul_nonneg (p.nn i)
      (count_nn _ (fun j => nn _ _)))
  have expand : g = fun x t =>
      (∑ y ∈ V, ∑ a, g y a * select y a x t) + rest x t := by
    funext x t
    by_cases yes : x ∈ V <;> simp [select,rest,yes,ite_and]
  conv => rhs; rw [expand,wt_linear,zero,add_zero]
  simp only [wt_sum,wt_factor]
  rw [gain,eval_atom,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro t _
  have px := (mem_filter.mp hx).2
  unfold kernel
  field_simp
  ring
end
end FlowShop.CurrentPaths.Joint.Endpoints
