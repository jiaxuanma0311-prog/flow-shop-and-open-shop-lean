import JointCoarseRoot
import JointRankBound
import JointSAT
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Records Joint.Endpoints Joint.Orders
open scoped Classical
noncomputable section
variable {P : ℕ} {B : ℝ} {hp : 2 ≤ P} {R : Raw P (2^(D 26 P)) (Ω 26 P)}
theorem Ready.coarse_bound (v : Ready (by decide : 2 ≤ 26) hp R)
    (large : 240*depthFactor (2^26) ≤ P)
    (e : ℕ) (he : e < P) (A : Finset (ℕ × ℕ)) (k : R.I) :
    let g := R.gen e he
    let a := g.sample A k
    readsJ a (Cross.plan a (rounds g.c.β P)) ≤ 100 := by
  intro g a
  have hb : g.c.β = β := by unfold g; rw [v.cfg];rfl
  have eta : a.cfg.η = 1/(P:ℝ)^100 := by
    change (R.gen e he).c.η = _
    rw [v.cfg];rfl
  have sm : a.cfg.β ≤ 1/4 := by change g.c.β ≤ _; rw [hb];norm_num [β]
  have p : (0:ℝ) < P := by positivity
  have fit : a.cfg.η ≤ (2/(P:ℝ)^50)^2/2 := by
    rw [eta,div_pow,←pow_mul,show 50*2 = (100:ℕ) by decide]
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0:ℝ) < (P:ℝ)^100 by positivity]
  have dep : a.d = D 26 P := v.depth e he
  have bound : a.d ≤ P^2 := dep.le.trans (depth_square large)
  have lim : a.j < 2*(2^26)*P := v.height e he
  have hj : a.j < a.d := by
    rw [dep]
    unfold D depthFactor
    exact lim.trans_le (Nat.mul_le_mul_right P (by norm_num))
  obtain ⟨num,idx⟩ := v.idx
  have hk : a.k < P := by
    change (R.gen e he).index k < P
    rw [idx]
    exact (num k).isLt.trans_le (Nat.log2_self_le (by omega))
  have time : ((Window.lengthAt P e*P:ℕ):ℝ) ≤ 6*P*a.S := by
    push_cast
    have t : (Window.lengthAt P e:ℝ)/6 ≤ a.S := g.enough
    linarith [mul_le_mul_of_nonneg_right t p.le]
  rw [hb]
  apply (Cross.reads a (rounds β P) (L:=(P:ℝ)^6) (by positivity) sm (by positivity) fit).trans
  exact Cross.scale_cost hp bound hj a.sp time (by rw [dep];exact truncation lim hk)
end
end SharpFlow.Advice.Eliminate.Traversal
