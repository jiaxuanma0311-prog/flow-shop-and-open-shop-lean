import JointClaimA3
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample Joint.Endpoints
open Joint.Table Reveal Finset Real
open scoped Classical
noncomputable section
variable {P : ℕ} {hp : 2 ≤ P} {R : Raw P (2^(D 26 P)) (Ω 26 P)}

theorem Ready.claim_A3 (v : Ready (by decide : 2 ≤ 26) hp R)
    (large : 240*depthFactor (2^26) ≤ P) (big : Orders.threshold 26 ≤ P)
    (e : ℕ) (he : e < P) (A : Finset (ℕ × ℕ))
    (ha : ∀ z ∈ A, z.1 < 2^(D 26 P) ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P)
    (short : (A.card:ℝ)/(↑(2^(D 26 P):ℕ):ℝ) < Forest.cap (R.gen e he).c (R.gen e he).j)
    (many : (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split)) :
    let g := R.gen e he
    ∑ k : Good A (R.family.path e) R.split,
      kl (g.sample A k.val).F (refLaw A (Forest.cap g.c g.j)) ≤
        (Fintype.card (Good A (R.family.path e) R.split):ℝ)*cost 501 100 := by
  intro g
  obtain ⟨small,r,f,c,ff,fc,rf,ok,grouping,readCharge,coarse,overlap⟩ :=
    (v.closed_comparisons large big) e he A ha short many
  have hb : g.c.β = β := by unfold g; rw [v.cfg]; rfl
  have heta : g.c.η = 1/(P:ℝ)^100 := by unfold g; rw [v.cfg]; rfl
  have replace (k : Good A (R.family.path e) R.split) :
      let a := g.sample A k.val
      C a small (scale a (r+rounds g.c.β P)) ≤ 8*charge a.F (f k)+3 := by
    intro a
    obtain ⟨num,idx⟩ := v.idx
    have hk : a.k < P := by
      change (R.gen e he).index k.val < P
      rw [idx]
      exact (num k.val).isLt.trans_le (Nat.log2_self_le (by omega))
    have dep : a.d = D 26 P := v.depth e he
    have bound : a.d ≤ P^2 := dep.le.trans (depth_square large)
    apply (replace_reads a hp dep bound (v.height e he) hk heta small _).trans
    have j := (reads_info a (scale a (r+rounds g.c.β P))).trans
      (mul_le_mul_of_nonneg_left (readCharge k) (by norm_num))
    exact add_le_add j (by norm_num)
  let E := g.measured A (fun k : Good A (R.family.path e) R.split => k.val)
    (v.depth e he) (v.label e he) hp (by unfold Window.lengthAt; exact Nat.one_le_pow _ _ (by decide))
    (depth_square large) heta (by rw [hb]; norm_num [β]) small
    (show 0 < θ by norm_num [θ]) (by rw [hb]; norm_num [θ,β])
    (by norm_num [θ]) short r f c ff fc rf ok 501 100 grouping replace coarse overlap
  have h : E.limit = cost 501 100 := by
    change 2*((log 2+1+501+8+θ*(776*100+129*3+8*g.c.β))+776*θ*(log 13+8)) = _
    rw [hb]; rfl
  rw [←h]
  let a := fun k : Good A (R.family.path e) R.split => g.sample A k.val
  have hj : 0 < (2:ℕ)^(D 26 P) := by positivity
  have sp := positive g.c g.j
  have supp := fun k => ac A (a k) hj sp
    (fun x u hh => (Greedy.valid A (g.label x).val u hh).2)
  exact divergence_from_scales (fun i => (a i).F) _ _ _ _
    (fun i => (a i).nn) (ref_nn A hj sp) E.pos supp (fun i => (a i).total)
    (ref_total A hj sp) E.norm E.zp E.ratio E.ff E.fc E.rf E.ok E.bp E.bu E.tp
    E.sq E.small E.en E.C E.Y E.cn E.step E.tail E.replace E.coarse E.potential E.overlap

theorem paths_fixed :
    ∃ d : ℕ, 6 ≤ d ∧ ∀ (P : ℕ) (hp : 2 ≤ P) (R : Raw P (2^(D 26 P)) (Ω 26 P)),
      Ready (by decide : 2 ≤ 26) hp R → 240*depthFactor (2^26) ≤ P → Orders.threshold 26 ≤ P →
      ∀ e, e < P → Window.PathBound (R.family.path e) 1 d (2^(D 26 P)) P := by
  obtain ⟨d,fit⟩ := denominator_exists 501 100
  exact ⟨d,fit.1,fun _ _ _ v size big => v.paths_of_comparisons size fit
    (v.closed_comparisons size big)⟩
end
end SharpFlow.Advice.Eliminate.Traversal
