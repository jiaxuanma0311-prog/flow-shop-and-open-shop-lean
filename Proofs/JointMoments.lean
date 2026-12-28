import JointRun
namespace FlowShop.CurrentPaths.Joint
open Finset Real
noncomputable section
variable {X : Type} {T : ℕ} {c : Config} {s l : ℝ}

namespace Trace
structure Stats (p : Law (Trace X T)) (s : ℝ) : Prop where
  first : p.E gross = s
  second : p.E (fun u => u.gross^2) ≤ 2*s^2
  laplace : ∀ r : ℝ, 0 ≤ r → p.E (fun u => exp (-r*u.gross)) ≤ 1/(1+r*s)

/-- No geometric completion or infinite recursion is needed to control
the lower tail. Budget is credited at a cutoff and charged back as loss. -/
theorem const_stats (p : Law (Trace X T)) (sp : 0 < s)
    (eq : ∀ z, (p.read z).gross = s) : Stats p s := by
  constructor
  · simp [Law.E,eq,← sum_mul,p.one]
  · simp only [Law.E,eq,← sum_mul,p.one,one_mul]
    nlinarith [sq_nonneg s]
  · intro r hr
    simp only [Law.E,eq,← sum_mul,p.one,one_mul,neg_mul,exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity : 0 < 1+r*s)).mpr (by linarith [add_one_le_exp (r*s)])

theorem seq_stats (p : Law (Trace X T)) (q : Clock T → Law (Trace X T))
    (a : Stats p l) (b : ∀ t, Stats (q t) s) :
    (seq p q).E gross = l+s ∧
    (seq p q).E (fun u => u.gross^2) ≤ 2*l^2+2*l*s+2*s^2 ∧
    ∀ r : ℝ, 0 ≤ r →
      (seq p q).E (fun u => exp (-r*u.gross)) ≤ 1/(1+r*l) * (1/(1+r*s)) := by
  refine ⟨?_,?_,?_⟩
  · rw [additive p q gross (by intros; rfl),a.first]
    simp only [fun t => (b t).first,Law.constE]
  · rw [seqE]
    calc
      _ ≤ p.E (fun u => u.gross^2 + (2*s)*u.gross + 2*s^2) := by
        refine p.mono (fun i => ?_)
        simp only [append,add_sq,Law.plus,Law.constE,Law.scale,(b _).first]
        linarith [(b (p.read i).out).second]
      _ ≤ _ := by
        rw [Law.plus,Law.plus,Law.constE,Law.scale,a.first]
        linarith [a.second]
  · intro r hr
    rw [seqE]
    have d : 0 ≤ 1/(1+r*s) := le_trans (by
      exact sum_nonneg fun i _ => mul_nonneg ((q 0).nn i) (exp_pos _).le) ((b 0).laplace r hr)
    calc
      _ ≤ p.E (fun u => 1/(1+r*s) * exp (-r*u.gross)) := by
        refine p.mono (fun i => ?_)
        simp only [append,mul_add,exp_add,Law.scale]
        rw [mul_comm (1/(1+r*s))]
        exact mul_le_mul_of_nonneg_left ((b _).laplace r hr) (exp_pos _).le
      _ ≤ _ := by
        rw [Law.scale,mul_comm (1/(1+r*s))]
        exact mul_le_mul_of_nonneg_right (a.laplace r hr) d

theorem branch_stats (t : Clock T) (p : Law (Trace X T)) (q : Clock T → Law (Trace X T))
    (a : Stats p l) (b : ∀ u, Stats (q u) s) (lp : 0 < l) (sp : 0 < s)
    (rel : (1+2*c.β)*l = s) : Stats (branch c t p q) s := by
  obtain ⟨e,f,g⟩ := seq_stats p q a b
  unfold branch
  constructor
  · rw [Law.forkE,e,a.first,(b t).first]
    linear_combination rel / 2
  · rw [Law.forkE]
    have z := add_le_add (add_le_add (mul_le_mul_of_nonneg_left a.second
      (by norm_num : (0:ℝ) ≤ 1/2)) (mul_le_mul_of_nonneg_left (b t).second
        (sub_nonneg.mpr c.hi))) (mul_le_mul_of_nonneg_left f c.lo)
    refine z.trans (le_of_eq ?_)
    linear_combination (l+s)*rel
  · intro r hr
    rw [Law.forkE]
    have z := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (a.laplace r hr)
      (by norm_num : (0:ℝ) ≤ 1/2)) (mul_le_mul_of_nonneg_left ((b t).laplace r hr)
        (sub_nonneg.mpr c.hi))) (mul_le_mul_of_nonneg_left (g r hr) c.lo)
    refine z.trans (le_of_eq ?_)
    have hl : 0 < 1+r*l := by positivity
    have hs : 0 < 1+r*s := by positivity
    rw [← rel] at hs ⊢
    field_simp
    ring

theorem Stats.corrected {p : Law (Trace X T)} (h : Stats p s)
    (c : Config) (flag : Bool) (t : Clock T) : Stats (correct c flag t p) s := by
  cases flag
  · exact h
  · unfold correct
    simp only [↓reduceIte]
    constructor
    · rw [Law.unchanged _ _ _ _ _ _ (by intro x; rfl),h.first]
    · rw [Law.unchanged _ _ _ _ _ _ (by intro x; rfl)]
      exact h.second
    · intro r hr
      rw [Law.unchanged _ _ _ _ _ _ (by intro x; rfl)]
      exact h.laplace r hr
end Trace

open Trace
theorem Tree.stats (step : X → Clock T → Clock T) (tr : Tree c X s) (t : Clock T) :
    Stats (Tree.run step tr t) s := by
  induction tr generalizing t with
  | leaf p => rw [Tree.run]; exact const_stats _ (by norm_num) (fun _ => rfl)
  | cut h => rw [Tree.run]; exact const_stats _ h (fun _ => rfl)
  | node h flag a b ha hb =>
    rw [Tree.run]
    exact (branch_stats t _ _ (ha t) hb a.positive b.positive h).corrected c flag t
end
end FlowShop.CurrentPaths.Joint

