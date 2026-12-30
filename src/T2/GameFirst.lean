import T2.GameProgram
import T2.GamePaper

namespace FinalT2.GamePaper
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate
open Build GameProgram
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 9000

variable {H : SharpFlow.Tests.Ports.Numbered.Provider}
  {p : Parameters} {E : Work.Provider p} {a z c : ℕ}

/-- The first descent starts at the exact top scale computed on the
    padded formula. This instance does not assume any decoder output,
    game, degree bound, satisfactory labeling or soundness statement. -/
theorem first (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (E : Work.Provider p) (ok : p.Fits a) (hz : 1024*a ≤ z)
    (large : (minimum p a)^z ≤ c) (xs : List Clause) :
    let T := 2*Build.width (GameProgram.t c xs+1) z
    let n := depth T (N c xs)
    ∃ (u : ℕ) (G : Bundle) (q : ℕ), u^8 = T^(8^n) ∧
      N c xs ≤ u^8 ∧ u^8 ≤ (N c xs)^8 ∧
      q.Prime ∧ (u^8)^2 ≤ q ∧ q < 2*(u^8)^2 ∧
      (SAT xs → G.game.Perfect) ∧
      (¬ SAT xs → G.game.RobustSound (1 / (u:ℝ)^2)) ∧
      (∀ y, Fintype.card (G.game.Incoming y) = 8*(u^8)) ∧
      Fintype.card G.S = q ∧ Fintype.card G.S ≤ u^24 ∧
      (∀ x, Fintype.card (Tight.Old G x) ≤ u^(30*a)) := by
  intro T n
  have ha := ok.1
  have base : 16 ≤ minimum p a := le_max_left _ _
  have prime := GameInput.prime c xs
  have low : (minimum p a)^z ≤ GameProgram.t c xs+1 := large.trans prime.2.1
  have le : GameProgram.t c xs+1 ≤ N c xs := prime.2.2.1
  have w := width_ok (by omega : 10 ≤ a) hz
    ((Nat.pow_le_pow_left (by omega : 8 ≤ minimum p a) _).trans low)
  have reach := (Nat.pow_le_pow_iff_left (by omega : z ≠ 0)).mp (low.trans w.1)
  have ht : minimum p a ≤ T := reach.trans (by unfold T;omega)
  have size : T < N c xs := by
    have lt : T < T^(32*a) := by
      have := Nat.pow_lt_pow_right (show 1 < T by omega) (by omega : 1 < 32*a)
      simpa only [pow_one] using this
    exact lt.trans_le ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans (w.2.2.trans le))
  have top := depth_ok (by omega : 2 ≤ T) size.le
  have top' : N c xs ≤ T^(8^n) ∧ T^(8^n) ≤ (N c xs)^8 := ⟨top.1,top.2.1⟩
  cases eq : n with
  | zero =>
    simp only [eq,pow_zero,pow_one] at top'
    omega
  | succ j =>
    rw [eq,pow_succ,pow_mul] at top'
    let u := T^(8^j)
    have lu : minimum p a ≤ u := ht.trans (Nat.le_self_pow (by positivity) _)
    have hi : 2 ≤ u^8 := by
      exact (show 2 ≤ u by omega).trans (Nat.le_self_pow (by decide) _)
    let d := GameInput.data c xs
    let s := Build.start d.F d.x d.v d.k (u^8) a hi ha top'.1
    have bound := Bounded.start (predicate d.F d.x d.v d.k)
      (top:=u^8) (h:=0) (by omega) (by omega : 10 ≤ a)
      ((Eliminate.Compact.vars _ _ _ _).trans top'.1)
    obtain ⟨G,q,pr,lo,up,_,_,gap,right,alphabet,short,left⟩ :=
      one_round H E s ok lu bound.built.separates bound.sizes.2
    exact ⟨u,G,q,by rw [pow_succ 8 j,pow_mul],top'.1,top'.2,pr,lo,up,
      fun sat => gap.1 ((GameInput.correct c xs).mpr sat),
      fun no => gap.2 (mt (GameInput.correct c xs).mp no),right,alphabet,short,left⟩

#print axioms first
end FinalT2.GamePaper

