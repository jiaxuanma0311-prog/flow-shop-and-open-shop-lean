import JointOrder
namespace FlowShop.CurrentPaths.Joint
open Finset Kernel
noncomputable section
variable {X : Type} {T : ℕ} {c : Config} {s : ℝ}
namespace Kernel

def MonotoneClock (g : K T) := Ordered g ∧ Forward g
theorem split_forward (cfg : Config) (p q : K T) (a : Forward p) (b : Forward q) :
    Forward (split cfg p q) := by
  rintro t (i|i|⟨i,j⟩)
  · exact a t i
  · exact b t i
  · exact (a t i).trans (b _ j)

theorem split_ordered (cfg : Config) (p q : K T) (a : Ordered p) (b : Ordered q) :
    Ordered (split cfg p q) := by
  intro n t u h
  have z : ((p u).bind q).E (bit n) ≤ ((p t).bind q).E (bit n) := by
    rw [Law.bindE,Law.bindE]
    have cmp : Dominates (fun _ => p t) (fun _ => p u) := fun _ k => a k h
    exact cmp.test _ (fun i => (indicator (q i) n).1) (b n) t
  simp only [split,Law.forkE]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (a n h) (by norm_num))
    (mul_le_mul_of_nonneg_left (b n h) (sub_nonneg.mpr cfg.hi))) (mul_le_mul_of_nonneg_left z cfg.lo)

/-- A marked node is charged only for replacing its independent scan
of the generated children. No comparison to the reference is an input. -/
inductive Implements (step : X → Clock T → Clock T) :
    {s : ℝ} → Tree c X s → K T → Prop
  | leaf (p : Law X) : Implements step (.leaf p) (fun t => p.map (fun x => step x t))
  | cut {s : ℝ} (sp : 0 < s) : Implements step (.cut sp) Law.pt
  | plain {l r : ℝ} {a : Tree c X l} {b : Tree c X r} {p q : K T}
      (h : (1+2*c.β)*l = r) (left : Implements step a p) (right : Implements step b q) :
      Implements step (.node h false a b) (split c p q)
  | block {l r : ℝ} {a : Tree c X l} {b : Tree c X r} {p q g : K T}
      (h : (1+2*c.β)*l = r) (left : Implements step a p) (right : Implements step b q)
      (ok : MonotoneClock g)
      (cost : ∀ t n, t.val < n → (g t).E (bit n) ≤ (split c p q t).E (bit n) + c.η) :
      Implements step (.node h true a b) g

variable {step : X → Clock T → Clock T} {tr : Tree c X s} {g : K T}

theorem earlier {a b : Clock T} (n : ℕ) (h : a ≤ b) : bit n b ≤ bit n a := by
  unfold bit
  have v : a.val ≤ b.val := h
  split_ifs <;> first | norm_num1; done | omega

theorem Implements.ordered (h : Implements step tr g) (adv : ∀ x t, t ≤ step x t)
    (mono : ∀ x, Monotone (step x)) : MonotoneClock g := by
  induction h with
  | leaf p =>
    refine ⟨?_,fun t i => adv (p.read i) t⟩
    intro n t u e
    simp only [Law.mapE]
    exact p.mono (fun _ => earlier n (mono _ e))
  | cut => exact ⟨fun n _ _ e => by simp only [Law.ptE]; exact earlier n e,fun _ _ => le_rfl⟩
  | plain _ _ _ a b =>
    exact ⟨split_ordered _ _ _ a.1 b.1,split_forward _ _ _ a.2 b.2⟩
  | block _ _ _ ok => exact ok

theorem Implements.comparison (h : Implements step tr g) (adv : ∀ x t, t ≤ step x t)
    (mono : ∀ x, Monotone (step x)) : Dominates (clock (Tree.run step tr)) g := by
  induction h with
  | leaf p => intro t n; simp only [clock,Tree.run,Law.mapE]; exact le_rfl
  | cut => intro t n; simp only [clock,Tree.run,Law.mapE,Law.ptE]; exact le_rfl
  | @plain l r a b p q _ _ right hp hq =>
    intro t n
    unfold clock
    rw [Tree.run]
    simp only [Trace.correct,Bool.false_eq_true,↓reduceIte]
    rw [branch_cdf]
    exact combine c hp hq (right.ordered adv mono).1 t n
  | @block l r a b p q out _ _ right ok cost hp hq =>
    let raw := fun t => Trace.branch c t (Tree.run step a t) (Tree.run step b)
    have valid (t) : Trace.ValidLaw step t (raw t) :=
      Trace.valid_branch c _ _ (Tree.valid step adv a t) (Tree.valid step adv b)
    have z : Dominates (clock (fun t => Trace.correct c true t (raw t))) out := by
      refine reset_step (c:=c) true raw (fun t i => (valid t i).later) out ok.2 ?_
      intro t n ht
      unfold clock raw
      rw [branch_cdf]
      exact (cost t n ht).trans (add_le_add (combine c hp hq (right.ordered adv mono).1 t n) le_rfl)
    intro t n
    unfold clock
    rw [Tree.run]
    exact z t n

end Kernel

namespace Records.Sample
open Forest Trace
variable {Z : Type} [DecidableEq Z] [Fintype Z]
theorem from_unadjusted (a : Sample Z T) (mono : ∀ x, Monotone (a.step x))
    (generated : Tree a.cfg Word a.S → K T)
    (impl : ∀ i, Implements a.step ((choose a.cfg a.block a.j a.d a.k []).read i)
      (generated ((choose a.cfg a.block a.j a.d a.k []).read i)))
    {δ : ℝ} (dp : 0 < δ) (small : a.cfg.η ≤ δ^2/2)
    (err : tail a.d (a.j+a.k)+a.d*δ ≤ 1/60)
    (pass : 9/20 ≤ (choose a.cfg a.block a.j a.d a.k []).E
      (fun tr => (generated tr a.start).E (bit (T+1)))) :
    1/20 ≤ ∑ p ∈ finite Z T, a.F p := by
  refine a.finite_mass dp small err (pass.trans ?_)
  rw [poll,Forest.traverse,Law.bindE]
  exact Law.mono _ (fun i => (impl i).comparison a.adv mono a.start (T+1))
end Records.Sample
end
end FlowShop.CurrentPaths.Joint

