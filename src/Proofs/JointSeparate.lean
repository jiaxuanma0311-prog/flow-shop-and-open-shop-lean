import JointDeficit
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest
noncomputable section
variable {T : ℕ} {c : Config} {s l : ℝ}
abbrev Test (T : ℕ) := Word → Clock T → ℝ
def wt (p : Law (Trace Word T)) (f : Test T) :=
  p.E (count (fun i => f i.x i.b))
def Upper (p : Law (Trace Word T)) (s : ℝ) (d : ℕ) (w : Word) :=
  ∀ f : Test T, (∀ x t, 0 ≤ f x t) →
    wt p f ≤ s*(uniform d w).E (fun x => ∑ t, f x t)
theorem upper_of_measure (p : Law (Trace Word T)) (s : ℝ) (d : ℕ) (w : Word)
    (H : ∀ f : Word → ℝ, (∀ i, 0 ≤ f i) →
      p.E (count (fun i => f i.x)) ≤ s*(uniform d w).E f) : Upper p s d w := by
  intro f fn
  apply le_trans _ (H _ (fun x => sum_nonneg fun t _ => fn x t))
  apply Law.mono
  intro i
  apply Occupancy.sum_compare
  exact fun a _ => single_le_sum (s:=univ) (fun t _ => fn a.x t) (mem_univ a.b)

theorem upper_grow (step : Word → Clock T → Clock T) (e : Law (Clock T)) (b : ℕ → Bool)
    (d j : ℕ) (w : Word) (a : ℕ) : Upper (emit step (grow c b d j w a) e) (cap c j) d w := by
  apply upper_of_measure
  intro f hf
  rw [emit,Law.bindE]
  exact (e.mono (g:=fun _ => cap c j * (uniform d w).E f)
    (fun _ => grow_measure c b step f hf d j w a _)).trans_eq (e.constE _)

theorem upper_start (step : Word → Clock T → Clock T) (t : Clock T) (b : ℕ → Bool)
    (d j k : ℕ) (w : Word) :
    Upper (traverse (choose c b j d k w) step t) (cap c j) d w := by
  apply upper_of_measure
  exact fun f hf => measure c b step f hf d k j w t

variable {d : ℕ} {w : Word} {u : Test T} {p q r : Law (Trace Word T)}
theorem split_below (orig : Below u (d+1) w p s) (sp : 0 < s) (lp : 0 < l)
    (left : Upper q l d (w++[false])) (right : Upper r s d (w++[true]))
    (pre : ∀ f : Test T, (∀ x t, 0 ≤ f x t) →
      wt p f ≤ ((s/l)*wt q f + wt r f)/2) :
    Below u d (w++[false]) q l ∧ Below u d (w++[true]) r s := by
  have reduce (b : Bool) (f : Test T) (hf : ∀ x t, 0 ≤ f x t) :
      s * gain u d (w++[b]) f ≤ (if b then wt r f else (s/l)*wt q f) := by
    let m := (idx w*2+1)*2^d
    let g : Test T := fun x t => if decide (m ≤ idx x) = b then f x t else 0
    have gn (x t) : 0 ≤ g x t := by unfold g; split; exact hf _ _; exact le_rfl
    have on (i : Bool) (a : (uniform d (w++[i])).Ω) (t : Clock T) :
        g ((uniform d (w++[i])).read a) t =
          if i = b then f ((uniform d (w++[i])).read a) t else 0 := by
      have e : decide (m ≤ idx ((uniform d (w++[i])).read a)) = i := by
        obtain ⟨v,y⟩ := interval d (w++[i]) a
        rw [idx_append] at v y
        cases i
        · exact decide_eq_false (not_le.mpr (by simpa [m,mul_comm] using y))
        · exact decide_eq_true (by simpa [m,mul_comm] using v)
      simp only [g,e]
    have val (i : Bool) : gain u d (w++[i]) g =
        if i = b then gain u d (w++[i]) f else 0 := by
      by_cases eq : i = b
      · simp only [eq, if_true,gain,Law.E,on]
      · simp [gain,Law.E,on,eq]
    have nul (i : Bool) (h : i ≠ b) :
        (uniform d (w++[i])).E (fun x => ∑ t, g x t) = 0 := by simp [Law.E,on,h]
    have mono (v : Law (Trace Word T)) : wt v g ≤ wt v f := by
      apply Law.mono
      intro j
      apply Occupancy.sum_compare
      intro a _
      dsimp only [g]
      split
      · exact le_rfl
      exact hf _ _
    have h := (orig g gn).trans (pre g gn)
    rw [halves,val,val] at h
    have l0 := left g gn
    have r0 := right g gn
    cases b
    · rw [nul true (by decide),mul_zero] at r0
      simp only [if_true,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,add_zero] at h ⊢
      linarith [mul_le_mul_of_nonneg_left (mono q) (div_pos sp lp).le]
    · rw [nul false (by decide),mul_zero] at l0
      simp only [Bool.false_eq_true,↓reduceIte,zero_add] at h ⊢
      linarith [mul_nonpos_of_nonneg_of_nonpos (div_pos sp lp).le l0,mono r]
  refine ⟨?_,fun f hf => reduce true f hf⟩
  intro f hf
  have h : s * gain u d (w++[false]) f ≤ s/l*wt q f := reduce false f hf
  rw [div_mul_eq_mul_div,le_div_iff₀ lp,mul_assoc] at h
  rw [mul_comm]
  exact le_of_mul_le_mul_left h sp
end
end FlowShop.CurrentPaths.Joint.Endpoints
