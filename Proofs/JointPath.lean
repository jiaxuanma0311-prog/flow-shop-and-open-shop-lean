import JointTable
namespace FlowShop.CurrentPaths.Joint
open Finset Real Records Records.Sample Reveal
noncomputable section
namespace Table
variable {J T : ℕ} {I : Type} [Fintype I]

/-- Inputs to the scale argument, evaluated at the actual clock records.
The pointwise and global estimates are separate obligations. -/
structure Scales (a : I → Sample (Fin J) T) (q : Cell J T → ℝ) where
  q₀ : Cell J T → ℝ
  pos : ∀ x, 0 < q₀ x
  norm : ∑ x, q₀ x = 1
  z : ℝ
  zp : 0 < z
  ratio : ∀ x, q x ≤ 13*z^2*q₀ x
  f : I → Reveal (Cell J T)
  c : I → Reveal (Cell J T)
  ff : ∀ i, full (f i)
  fc : ∀ i, full (c i)
  rf : ∀ i, Refines (f i) (c i)
  ok : ∀ i, Reveal.fair q₀ (f i)
  A : ℝ
  H : ℝ
  E : ℝ
  en : 0 ≤ E
  β : ℝ
  θ : ℝ
  bp : 0 < β
  bu : β ≤ 1
  tp : 0 < θ
  sq : θ^2 = β
  small : 3*(776*θ) ≤ 1/2
  C : I → ℝ
  cn : ∀ i, 0 ≤ C i
  Y : I → ℕ → ℝ
  n : ℕ
  step : ∀ k i, i < n → Y k i ≤ (E+3*C k)+(1-β/4)*Y k (i+1)
  tail : ∀ k, (1-β/4)^n * Y k n ≤ 1
  replace : ∀ k, C k ≤ 8*charge (a k).F (f k)+E
  coarse : ∀ k, charge (a k).F (c k) ≤ H
  potential : ∀ k, kl (a k).F q ≤ A + θ*C k + 8*(β^2/θ)*Y k 0
  overlap : z * (∑ k, G (f k) (c k) q) ≤ (Fintype.card I : ℝ)

def Scales.limit {a : I → Sample (Fin J) T} {q : Cell J T → ℝ} (D : Scales a q) :=
  2*((D.A+D.θ*(776*D.H+129*D.E+8*D.β))+776*D.θ*(log 13+8))

/-- The conditions for a single good parameter. -/
structure Run (A : Finset (ℕ × ℕ)) (a : Sample (Fin J) T) where
  allowed : ∀ x u, (a.step x u).val < T+1 → ((a.label x).val,(a.step x u).val) ∈ A
  mono : ∀ x, Monotone (a.step x)
  g : Tree a.cfg Forest.Word a.S → Kernel.K T
  impl : ∀ i, Kernel.Implements a.step ((Forest.choose a.cfg a.block a.j a.d a.k []).read i)
    (g ((Forest.choose a.cfg a.block a.j a.d a.k []).read i))
  δ : ℝ
  dp : 0 < δ
  small : a.cfg.η ≤ δ^2/2
  err : Forest.tail a.d (a.j+a.k)+a.d*δ ≤ 1/60
  pass : 9/20 ≤ (Forest.choose a.cfg a.block a.j a.d a.k []).E
    (fun tr => (g tr a.start).E (Kernel.bit (T+1)))

variable {A : Finset (ℕ × ℕ)} {a : I → Sample (Fin J) T} {s : ℝ}
theorem Run.mass {b : Sample (Fin J) T} (r : Run A b) :
    1/20 ≤ ∑ p ∈ finite (Fin J) T, b.F p :=
  b.from_unadjusted r.mono r.g r.impl r.dp r.small r.err r.pass

theorem Run.positive {b : Sample (Fin J) T} (r : Run A b) (hj : 0 < J) :
    0 < B A J T := by
  have ex : ∃ p ∈ finite (Fin J) T, 0 < b.F p := by
    by_contra! h
    have e := sum_nonpos h
    linarith [r.mass]
  obtain ⟨p,hp,u⟩ := ex
  have v := b.support (fun x t => (x.val,t.val) ∈ A) r.allowed p u (mem_filter.mp hp).2
  have pos : 0 < (slots J T A).card :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,v⟩⟩
  unfold B
  positivity

theorem lower (hj : 0 < J) (sp : 0 < s) (nonempty : Nonempty I)
    (r : ∀ i, Run A (a i)) (D : Scales a (refLaw A s)) :
    s * exp (-(20*(D.limit+log 2))) ≤ B A J T := by
  have hn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have supp := fun i => ac A (a i) hj sp (r i).allowed
  have bound := divergence_from_scales (fun i => (a i).F) _ _ _ _
    (fun i => (a i).nn) (ref_nn A hj sp) D.pos supp (fun i => (a i).total)
    (ref_total A hj sp) D.norm D.zp D.ratio D.ff D.fc D.rf D.ok D.bp D.bu D.tp
    D.sq D.small D.en D.C D.Y D.cn D.step D.tail D.replace D.coarse D.potential D.overlap
  exact table_lower _ _ (fun i => (a i).nn) (ref_nn A hj sp) supp (fun i => (a i).total)
    (ref_total A hj sp) _ ((r (Classical.choice nonempty)).positive hj) sp
    (fun i => (r i).mass) (ref_size A hj) hn bound

open scoped Classical in
theorem path_bound {Ω : Type} [Fintype Ω] {L p d P : ℕ} (path : Ω → Fin L → ℕ)
    (hj : 0 < J) (len : 0 < L) (hd : 0 < d)
    (prepare : ∀ A : Finset (ℕ × ℕ), (∀ z ∈ A, z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ L*P) →
      7*Fintype.card Ω ≤ 8*(univ.filter (fun w =>
        SharpFlow.Window.Reads (path w) A)).card →
      ∃ (T : ℕ) (I : Type) (_ : Fintype I) (_ : Nonempty I) (s : ℝ)
        (a : I → Sample (Fin J) T) (D : Scales a (refLaw A s)),
        (L:ℝ)/6 ≤ s ∧ (∀ i, (a i).S = s) ∧ (∀ i, Nonempty (Run A (a i))) ∧
        (p:ℝ)*6 ≤ d*exp (-(20*(D.limit+log 2)))) :
    SharpFlow.Window.PathBound path p d J P := by
  intro A hA pass
  obtain ⟨t,I,fi,hi,s,a,D,ls,_,runs,con⟩ := prepare A hA pass
  have sp : 0 < s := lt_of_lt_of_le (by positivity) ls
  have low := lower hj sp hi (fun i => Classical.choice (runs i)) D
  have hj' : (0:ℝ) < J := by positivity
  have h := (le_div_iff₀ hj').mp low
  have f : ((slots J t A).card:ℝ) ≤ A.card := by exact_mod_cast slot_count A
  have bound : (p:ℝ)*J*L ≤ (d:ℝ)*A.card := by
    have u := mul_le_mul_of_nonneg_right con (by positivity : 0 ≤ s * J)
    have v := mul_le_mul_of_nonneg_left ls (by positivity : 0 ≤ (p:ℝ)*6*J)
    have w := mul_le_mul_of_nonneg_left (h.trans f) (by positivity : 0 ≤ (d:ℝ))
    linarith
  exact_mod_cast bound
end Table
end
end FlowShop.CurrentPaths.Joint

