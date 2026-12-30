import GameCode

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

variable {X Y E L S K R : Type} [Fintype E] [Nonempty E] [Fintype Y]
  [Fintype S] [Nonempty S] [Field K] [Fintype K] [Fintype R] [Nonempty R]

namespace Projection
variable (G : Projection E X Y L S)

omit [Fintype S] [Nonempty S] in
theorem right_marginal (f : Y → ℝ) :
    avg (fun e => f (G.right e)) = ∑ y, G.prob y * f y := by
  rw [←G.uniform (fun y _ => f y)]
  simp_rw [←Finset.sum_mul,G.inc_total,one_mul]

/- For each old right vertex, Z y enumerates its incident edges,
   counting actual occurrences. The enumeration property is the
   change of variables from a uniform incoming edge to a uniform index. -/
theorem degree_reduction {v delta : ℝ} {d : ℕ} (sound : G.RobustSound v)
    (left : X → L) (Z : Y → Type) [∀ y, Fintype (Z y)] [∀ y, Nonempty (Z y)]
    (edge : ∀ y, Z y → E)
    (enumerates : ∀ y (f : E → ℝ), avg (fun z => f (edge y z)) = ∑ e, G.inc y e * f e)
    (step : ∀ y, Z y → R → Z y) (hd : 0 ≤ delta)
    (spectral : ∀ y (f : Z y → ℝ),
        avg (fun z => avg (fun r => f (step y z r)) ^ 2) ≤
        avg f ^ 2 + delta * avg (fun z => f z ^2))
    (code : S → Polynomial K) (inj : Function.Injective code)
    (short : ∀ s, (code s).natDegree ≤ d)
    (ans : ∀ y, Z y → K → K) :
    let valid (y : Y) (z : Z y) := G.valid (G.left (edge y z)) (left (G.left (edge y z)))
    let letter (y : Y) (z : Z y) := G.proj (edge y z) (left (G.left (edge y z)))
    (∑ y, G.prob y * avg (fun z => avg (fun t => avg
      (fun r => Code.hit code (valid y) (letter y) (ans y z) (step y z r) t)))) ^2 ≤
      v + delta + (d:ℝ) / cardR K := by
  intro valid letter
  let wins (y : Y) := avg (fun z => avg (fun t => avg
    (fun r => Code.hit code (valid y) (letter y) (ans y z) (step y z r) t)))
  let m (y : Y) (s : S) := avg (Code.target (valid y) (letter y) s)
  let b (y : Y) := (choose_favorite (m y)).choose
  have point (y : Y) : wins y ^2 ≤ (d:ℝ)/cardR K + (m y (b y) + delta) :=
    Code.reduction code (valid y) (letter y) inj short (ans y) (step y)
      delta hd (spectral y) (b y) (choose_favorite (m y)).choose_spec
  have comp : avg (fun e => m (G.right e) (b (G.right e))) ≤ v := by
    let f (y : Y) (e : E) := ind (G.validHit e (left (G.left e)) (b y))
    have ex (y : Y) : m y (b y) = ∑ e, G.inc y e * f y e := enumerates y (f y)
    rw [G.right_marginal (fun y => m y (b y))]
    simp_rw [ex]
    rw [G.uniform f]
    exact sound left b
  change (∑ y, G.prob y * wins y)^2 ≤ _
  rw [←G.right_marginal wins]
  refine le_trans (jensen _) (le_trans (avg_mono (fun e => point (G.right e))) ?_)
  rw [avg_add,avg_add,avg_const,avg_const]
  linarith

#print axioms degree_reduction
end Projection

end
end FlowShop.Game
