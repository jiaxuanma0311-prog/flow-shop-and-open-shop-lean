import JointCompiler
namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Kernel Seed Seed.Existence ScanLaw
noncomputable section
variable {A V U R X : Type} {T : ℕ}
variable (b : Block A X U (T+2)) (port : U → V → U) (table : R → ℕ → A × V)
def pack (ad : ∀ n x a u t, t ≤ b.clock n x a u t) (w : ℕ) (x : X) :
    Source (U × R) T where
  use z := ScanLaw.run b port table z.1 z.2 w x
  mono z := increasing b port table z.1 z.2 w x
  adv z := advancing b port table ad z.1 z.2 w x

theorem stack_has (d : ℕ) : Nonempty (Stack d) := by
  apply Fintype.card_pos_iff.mp
  rw [card]; positivity

variable [Fintype U] [Nonempty U] [Fintype R] [Nonempty R]
theorem packed (ad : ∀ n x a u t, t ≤ b.clock n x a u t) (w : ℕ) (x : X)
    (t : Clock T) (f : Clock T → ℝ) :
    ((pack b port table ad w x).law t).E f = (generated b port table w x t).E f := by
  simp only [pack,Source.law,generated,Law.bindE,Law.mapE,drawE,mean_product]

theorem Source.ordered (g : Source U T) : MonotoneClock g.law := by
  refine ⟨?_,fun t i => g.adv i t⟩
  intro n t s h
  simp only [Source.law,Law.mapE]
  exact Law.mono _ (fun i => earlier n (g.mono _ h))

variable [Fintype V] [Nonempty V] [Fintype A] [Nonempty A]

/-- Each boundary call has a uniform U-seed implementation. A complete
block consumes one more row. The same table may be used at every depth. -/
theorem stitch {P d : ℕ} {cfg : Config} (hp : 2 ≤ P)
    (w : width d < 2*P) (sz : 4^d ≤ P^4)
    (η : 1/(P:ℝ)^100 ≤ cfg.η) (coin : A → Mode) (coins : Coins cfg coin)
    (mix : mixes port (1/(P:ℝ)^300))
    (rows : good table (width d) (P^500) (1/(P:ℝ)^110))
    {step : X → Clock T → Clock T} {l s : ℝ}
    {L : Tree cfg X l} {D : Tree cfg X s} {p q : K T}
    (h : (1+2*cfg.β)*l = s) (left : Implements step L p) (right : Implements step D q)
    (scan : Fragment cfg U d (Kernel.split cfg p q)) :
    ∃ g : Source (U × R) T, Implements step (.node h true L D) g.law := by
  obtain ⟨xs,xlen,xrun⟩ := compiler coins scan
  let a := asBlock xs 0
  let x := Classical.choice (stack_has d)
  have ad : ∀ n i z u t, t ≤ a.clock n i z u t := fun n => (gateAt xs n).adv
  let o := pack a port table ad xs.length x
  refine ⟨o,Implements.block h left right o.ordered ?_⟩
  intro t n ht
  by_cases e : n < T+2
  · let cut : Clock T := ⟨n,e⟩
    have advice : good table xs.length (P^500) (1/(P:ℝ)^110) := by rwa [xlen]
    have len : xs.length < 2*P := xlen.trans_lt w
    have cs : Fintype.card (Stack d) ≤ P^4 := (card d).trans_le sz
    have z := block_test (target a cut) port table (net port (by positivity) mix (grid_error hp))
      (by positivity) (control_size hp cs) advice x t
    rw [compiled_value xs xrun 0 x cut t ht,← exact_value,← packed a port table ad] at z
    exact z.trans (add_le_add le_rfl ((scan_error hp len).trans η))
  · have k : bit (T:=T) n = fun _ => 1 := by
      funext i
      exact if_pos (by have := i.isLt; omega)
    rw [k,Law.constE,Law.constE]
    exact le_add_of_nonneg_right cfg.nn

omit [Fintype R] [Nonempty R] in
theorem paper_blocks {P d e : ℕ} {cfg : Config} (hp : 2 ≤ P)
    (w : width d < 2*P) (sz : 4^d ≤ P^4)
    (aw : Fintype.card (A × V) ≤ P^e)
    (η : 1/(P:ℝ)^100 ≤ cfg.η) (coin : A → Mode) (coins : Coins cfg coin) :
    ∃ rows : Rows P e → Fin (width d) → A × V,
    good (fun i => extend (rows i)) (width d) (P^500) (1/(P:ℝ)^110) ∧
    ∀ (port : U → V → U), mixes port (1/(P:ℝ)^300) →
    ∀ (step : X → Clock T → Clock T) (l s : ℝ) (L : Tree cfg X l)
      (D : Tree cfg X s) (p q : K T)
      (h : (1+2*cfg.β)*l = s), Implements step L p → Implements step D q →
      Fragment cfg U d (Kernel.split cfg p q) →
      ∃ g : Source (U × Rows P e) T, Implements step (.node h true L D) g.law := by
  obtain ⟨rows,hg,_⟩ := paper_table hp aw w
  exact ⟨rows,hg,fun port mix _ _ _ _ _ _ _ h a b =>
    stitch port _ hp w sz η coin coins mix hg h a b⟩
end
end FlowShop.CurrentPaths.Joint.Preorder

