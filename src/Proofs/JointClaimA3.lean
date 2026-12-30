import JointPotentialRoot
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Records Joint.Endpoints Joint.Orders
open Joint.Survival
open scoped Classical
noncomputable section
variable {P i : ℕ} {hp : 2 ≤ P} {R : Raw P (2^(D 26 P)) (Ω 26 P)}

theorem Ready.grouped (v : Ready (by decide : 2 ≤ 26) hp R)
    (large : 240*depthFactor (2^26) ≤ P) : Grouping R 501 := by
  intro e he A _ g _ k a small
  have hb : g.c.β = β := by unfold g;rw [v.cfg];rfl
  have eta : a.cfg.η = 1/(P:ℝ)^100 := by
    change (R.gen e he).c.η = _
    rw [v.cfg];rfl
  have p : (0:ℝ) < P := by positivity
  have fit : a.cfg.η ≤ (2/(P:ℝ)^50)^2/2 := by
    rw [eta,div_pow,←pow_mul,show 50*2 = (100:ℕ) by decide]
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0:ℝ) < (P:ℝ)^100 by positivity]
  have dep : a.d = D 26 P := v.depth e he
  have bound : a.d ≤ P^2 := dep.le.trans (depth_square large)
  have lim : a.j < 2*(2^26)*P := v.height e he
  obtain ⟨num,idx⟩ := v.idx
  have hk : a.k < P := by
    change (R.gen e he).index k.val < P
    rw [idx]
    exact (num k.val).isLt.trans_le (Nat.log2_self_le (by omega))
  have high : a.S ≤ (4:ℝ)^P := by
    apply (v.capUpper e he).trans
    apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have lab : a.label = Forest.index (D 26 P) := v.label e he
  have strict : Strict a := fun x t h => (Greedy.valid A (g.label x).val t h).1
  rw [hb]
  have est := potential_root lab dep strict (q:=(P:ℝ)^6) (by positivity) (rounds β P)
    small (θ:=θ) (by norm_num [θ]) (by norm_num [θ]) (by positivity) fit
  rw [eta] at est
  have pay := cheap hp dep bound lim hk a.sp high
  apply est.trans
  apply le_trans (add_le_add le_rfl pay)
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem final_potential (large : 240*depthFactor (2^26) ≤ i+2) : PotentialAt i 501 :=
  fun _ v => v.grouped large

theorem closed_local (large : 240*depthFactor (2^26) ≤ i+2)
    (big : Orders.threshold 26 ≤ i+2) : LocalBounds i 501 100 :=
  local_of_potential large big (final_potential large)

theorem Ready.closed_comparisons (v : Ready (by decide : 2 ≤ 26) hp R)
    (large : 240*depthFactor (2^26) ≤ P) (big : Orders.threshold 26 ≤ P) :
    Comparisons R 501 100 := v.one large big (v.grouped large)
end
end SharpFlow.Advice.Eliminate.Traversal
