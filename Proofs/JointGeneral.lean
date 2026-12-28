import JointClaimA3

namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample
open Joint.Endpoints Joint.Orders Joint.Table Joint.Survival
open Reveal Finset Real
open scoped Classical
noncomputable section

variable {b P : ℕ} {hp : 2 ≤ P} {hb : 2 ≤ b}
    {R : Raw P (2^(D b P)) (Ω b P)}

/-- Decreasing the dyadic branching probability only enlarges the
separation of the scales.  The estimates at b = 26 remain valid. -/
theorem dyadic_comparison {x : ℝ} (large_b : 26 ≤ b) (size : 2 ≤ P)
    (cfg : x = 1/(2:ℝ)^b) :
    x ≤ β ∧ √x ≤ θ ∧ rounds β P ≤ rounds x P := by
  have le : x ≤ β := by
    rw [cfg]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) large_b)
  have xp : 0 < x := by rw [cfg]; positivity
  refine ⟨le,?_,?_⟩
  · apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num [θ],le.trans (by norm_num [θ,β])⟩
  · apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast (by omega : 1 ≤ P)))) xp le

/-- Both single-parameter estimates on the actual joint traversal.
The observations and the strict clock are those of the greedy reader. -/
theorem Ready.dyadic_point (v : Ready hb hp R) (large_b : 26 ≤ b)
    (large : 240*depthFactor (2^b) ≤ P)
    (e : ℕ) (he : e < P) (A : Finset (ℕ × ℕ)) (k : R.I) :
    let g := R.gen e he
    let r := rounds g.c.β P
    let a := g.sample A k
    ∀ small : g.c.β ≤ 1/4,
      (∑ z, Occupancy.charge a z) ≤ 501 + J a small √g.c.β (scale a r) ∧
      readsJ a (Cross.plan a r) ≤ 100 := by
  intro g r a small
  have cfg : g.c = dyadic b P hb hp := v.cfg e he
  have eq : g.c.β = 1/(2:ℝ)^b := by rw [cfg]; rfl
  obtain ⟨_,su,rl⟩ := dyadic_comparison large_b hp eq
  have fit : a.cfg.η ≤ (2/(P:ℝ)^50)^2/2 := by
    change g.c.η ≤ _
    rw [cfg]
    exact dyadic_small b P hb hp
  have eta : a.cfg.η = 1/(P:ℝ)^100 := by change g.c.η = _; rw [cfg]; rfl
  have p : (0:ℝ) < P := by positivity
  have dep : a.d = D b P := v.depth e he
  have bound : a.d ≤ P^2 := dep.le.trans (depth_square large)
  have lim : a.j < 2*(2^b)*P := v.height e he
  obtain ⟨num,idx⟩ := v.idx
  have hk : a.k < P := by
    change (R.gen e he).index k < P
    rw [idx]
    exact (num k).isLt.trans_le (Nat.log2_self_le (by omega))
  have denom : (2:ℝ)^(rounds β P) ≤ 2^r := pow_le_pow_right₀ (by norm_num) rl
  constructor
  · have high : a.S ≤ (4:ℝ)^P := by
      apply (v.capUpper e he).trans
      apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have lab : a.label = Forest.index (D b P) := v.label e he
    have strict : Strict a := fun x t h => (Greedy.valid A (g.label x).val t h).1
    have est := potential_root lab dep strict (q:=(P:ℝ)^6) (by positivity) r
      small (Real.sqrt_nonneg g.c.β) (su.trans (by norm_num [θ])) (by positivity) fit
    rw [eta] at est
    have pay := cheap hp dep bound lim hk a.sp high
    have ln := log_nonneg (le_add_of_nonneg_right a.sp.le)
    have pc : price a r ≤ 8*(1+log (1+a.S))/(2:ℝ)^(rounds β P) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) denom
    apply est.trans
    have bill := (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left pc (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
      (Nat.cast_nonneg a.d)).trans pay
    exact (add_le_add le_rfl bill).trans (by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  · have hj : a.j < a.d := by
      rw [dep]
      unfold D depthFactor
      exact lim.trans_le (Nat.mul_le_mul_right P (by omega))
    have time : ((Window.lengthAt P e*P:ℕ):ℝ) ≤ 6*P*a.S := by
      push_cast
      have t : (Window.lengthAt P e:ℝ)/6 ≤ a.S := g.enough
      linarith [mul_le_mul_of_nonneg_right t p.le]
    have pay := Cross.scale_cost (x:=tail a.d (a.j+a.k)) hp bound hj a.sp time (by rw [dep];exact truncation lim hk)
    apply (Cross.reads a r (L:=(P:ℝ)^6) (by positivity) small (by positivity) fit).trans
    apply le_trans _ pay
    have sp := a.sp
    gcongr

/-- Fine and coarse observations of the same samples, including the
overlap estimate summed over the good parameters. -/
theorem Ready.dyadic_scales (v : Ready hb hp R) (large_b : 26 ≤ b)
    (large : 240*depthFactor (2^b) ≤ P) (big : Orders.threshold b ≤ P)
    (e : ℕ) (he : e < P) (A : Finset (ℕ × ℕ))
    (short : (A.card:ℝ)/(↑(2^(D b P):ℕ):ℝ) < Forest.cap (R.gen e he).c (R.gen e he).j)
    (many : (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split)) :
    let g := R.gen e he
    ∃ E : Scales (fun k : Good A (R.family.path e) R.split => g.sample A k.val)
        (refLaw A (Forest.cap g.c g.j)), E.limit ≤ cost 501 100 := by
  intro g
  have hl : 1 ≤ Window.lengthAt P e := by
    unfold Window.lengthAt
    exact Nat.one_le_pow _ _ (by decide)
  have eq : g.c.β = 1/(2:ℝ)^b := by unfold g; rw [v.cfg]; rfl
  have eta : g.c.η = 1/(P:ℝ)^100 := by unfold g; rw [v.cfg]; rfl
  obtain ⟨bl,su,_⟩ := dyadic_comparison large_b hp eq
  have small : g.c.β ≤ 1/4 := bl.trans (by norm_num [β])
  have tiny : 3*(776*√g.c.β) ≤ 1/2 := by
    linarith only [su,show 3*(776*θ) ≤ 1/2 by norm_num [θ]]
  have bp : 0 < g.c.β := by rw [eq]; positivity
  obtain ⟨num,agree⟩ := v.idx
  let K := Good A (R.family.path e) R.split
  let idx := fun k : K => num k.val
  have inj : Function.Injective idx := fun _ _ h => Subtype.ext (num.injective h)
  let a := fun k : K => g.sample A k.val
  let s := Forest.cap g.c g.j
  let r := rounds g.c.β P
  let f := fun k : K => order (T:=Window.lengthAt P e*P) (D b P) s
    (finer g.c r) g.j (idx k).val (fine_nest g.c r)
  let h := fun k : K => order (T:=Window.lengthAt P e*P) (D b P) s
    (slower g.c r) g.j (idx k).val (slow_nest g.c r)
  have estimates := fun k : K => v.dyadic_point large_b large e he A k.val small
  have replace (k : K) : C (a k) small (scale (a k) (r+r)) ≤ 8*charge (a k).F (f k).tree+3 := by
    have hk : (a k).k = (idx k).val := agree e he k.val
    have hk' : (a k).k < P := by
      rw [hk]
      exact (idx k).isLt.trans_le (Nat.log2_self_le (by omega))
    have dep : (a k).d = D b P := v.depth e he
    have bound : (a k).d ≤ P^2 := dep.le.trans (depth_square large)
    apply (replace_reads (a k) hp dep bound (v.height e he) hk' eta small _).trans
    have fin : readsJ (a k) (scale (a k) (r+r)) ≤ charge (a k).F (f k).tree := by
      rw [(f k).formula,←hk]
      exact (exact_charge (a k) (v.label e he) dep (finer g.c r) _ (fun _ => rfl)).ge
    exact add_le_add ((reads_info (a k) _).trans
      (mul_le_mul_of_nonneg_left fin (by norm_num))) (by norm_num)
  have coarse_le (k : K) : charge (a k).F (h k).tree ≤ 100 := by
    have hk : (a k).k = (idx k).val := agree e he k.val
    rw [(h k).formula,← hk]
    exact (exact_charge (a k) (v.label e he) (v.depth e he) (slower g.c r)
      (Cross.plan (a k) r) (fun _ => rfl)).le.trans (estimates k).2
  have overlap : √(P:ℝ) * (∑ k : K, G (f k).tree (h k).tree (refLaw A s)) ≤
      (Fintype.card K:ℝ) := by
    have len := Fintype.card_congr num
    rw [Fintype.card_fin] at len
    have size : (P:ℝ)/4 ≤ Fintype.card K := by
      have p : P < 2^(P.log2+1) := Nat.lt_log2_self
      rw [pow_succ,← len] at p
      have cast : (P:ℝ) < Fintype.card R.I * 2 := by exact_mod_cast p
      unfold K
      linarith only [cast,many]
    have pos : 0 < (2:ℕ)^(D b P) := by positivity
    have ps : 0 < s := positive _ _
    let p : Weights (2^(D b P)) (Window.lengthAt P e*P) := refLaw A s
    have bound (z) : p z ≤ (13*(P:ℝ))*product s z := by
      have l := product_ratio A pos ps (le_trans (by decide) hp) hl g.enough z
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at l
    have shift := ahead (T:=Window.lengthAt P e*P) g.c eq r
    have av := average idx inj p (ref_nn A pos ps) (ref_total A pos ps) ps (by positivity) bound
      (fine_nest _ _) shift f h
    refine (mul_le_mul_of_nonneg_left av (Real.sqrt_nonneg _)).trans (le_trans ?_ size)
    unfold r
    rw [eq]
    exact small_shift big
  let E := g.measured A (fun k : K => k.val)
    (v.depth e he) (v.label e he) hp hl (depth_square large) eta bp small
    (Real.sqrt_pos.2 bp) (Real.sq_sqrt bp.le) tiny short r (fun k => (f k).tree)
    (fun k => (h k).tree) (fun k => (f k).complete) (fun k => (h k).complete)
    (fun k => (f k).more (h k) (comparison g.c r)) (fun k => (f k).ok)
    501 100 (fun k => (estimates k).1) replace coarse_le overlap
  refine ⟨E,?_⟩
  change 2*((log 2+1+501+8+√g.c.β*(776*100+129*3+8*g.c.β))+776*√g.c.β*(log 13+8)) ≤ _
  have l := log_nonneg (by norm_num : (1:ℝ) ≤ 13)
  have tnn : 0 ≤ θ := by norm_num [θ]
  unfold cost
  gcongr

/-- Claim A.3, with the same absolute bound at every b ≥ 26. -/
theorem Ready.claim_A3_general (v : Ready hb hp R) (large_b : 26 ≤ b)
    (large : 240*depthFactor (2^b) ≤ P) (big : Orders.threshold b ≤ P)
    (e : ℕ) (he : e < P) (A : Finset (ℕ × ℕ))
    (short : (A.card:ℝ)/(↑(2^(D b P):ℕ):ℝ) < Forest.cap (R.gen e he).c (R.gen e he).j)
    (many : (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split)) :
    let g := R.gen e he
    ∑ k : Good A (R.family.path e) R.split,
      kl (g.sample A k.val).F (refLaw A (Forest.cap g.c g.j)) ≤
        (Fintype.card (Good A (R.family.path e) R.split):ℝ)*cost 501 100 := by
  intro g
  obtain ⟨E,le⟩ := v.dyadic_scales large_b large big e he A short many
  let a := fun k : Good A (R.family.path e) R.split => g.sample A k.val
  have hj : 0 < (2:ℕ)^(D b P) := by positivity
  have sp := positive g.c g.j
  have supp := fun k => ac A (a k) hj sp
    (fun x u hh => (Greedy.valid A (g.label x).val u hh).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
  exact divergence_from_scales (fun i => (a i).F) _ _ _ _
    (fun i => (a i).nn) (ref_nn A hj sp) E.pos supp (fun i => (a i).total)
    (ref_total A hj sp) E.norm E.zp E.ratio E.ff E.fc E.rf E.ok E.bp E.bu E.tp
    E.sq E.small E.en E.C E.Y E.cn E.step E.tail E.replace E.coarse E.potential E.overlap

/-- Uniform-average form for a table read by at least seven eighths of
the actual seeds.  The count of good parameters follows from the pass
hypothesis, so the average is over a nonempty set. -/
theorem Ready.claim_A3_average (v : Ready hb hp R) (large_b : 26 ≤ b)
    (large : 240*depthFactor (2^b) ≤ P) (big : Orders.threshold b ≤ P)
    (e : ℕ) (he : e < P) (A : Finset (ℕ × ℕ))
    (short : (A.card:ℝ)/(↑(2^(D b P):ℕ):ℝ) < Forest.cap (R.gen e he).c (R.gen e he).j)
    (pass : 7*Fintype.card (Ω b P) ≤ 8*(univ.filter (fun w =>
      Window.Reads (R.family.path e w) A)).card) :
    let g := R.gen e he
    let K := Good A (R.family.path e) R.split
    0 < Fintype.card K ∧
    (∑ k : K, kl (g.sample A k.val).F (refLaw A (Forest.cap g.c g.j))) /
        (Fintype.card K:ℝ) ≤ 1100 := by
  intro g K
  have enough := many A _ R.split pass
  obtain ⟨num,_⟩ := v.idx
  have ip : (0:ℝ) < Fintype.card R.I := by
    rw [Fintype.card_congr num, Fintype.card_fin]
    positivity
  have kp : (0:ℝ) < Fintype.card K := (half_pos ip).trans_le enough
  refine ⟨by exact_mod_cast kp, (div_le_iff₀ kp).mpr ?_⟩
  have c : cost 501 100 ≤ 1100 := by
    unfold cost θ β
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  apply (v.claim_A3_general large_b large big e he A short enough).trans
  rw [mul_comm (1100:ℝ)]
  exact mul_le_mul_of_nonneg_left c kp.le

theorem Ready.capacity_general {d : ℕ} (v : Ready hb hp R) (large_b : 26 ≤ b)
    (large : 240*depthFactor (2^b) ≤ P) (big : Orders.threshold b ≤ P)
    (fit : Fits 501 100 d) : CapacityInput R 1 d := by
  intro e he A _ g short many
  obtain ⟨E,le⟩ := v.dyadic_scales large_b large big e he A short many
  refine ⟨E,?_⟩
  rw [Nat.cast_one,one_mul]
  apply fit.2.trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [le])) (Nat.cast_nonneg _)

/-- A single denominator works simultaneously for all the dyadic parameters. -/
theorem paths_general :
    ∃ d : ℕ, 6 ≤ d ∧ ∀ (b P : ℕ) (hb : 2 ≤ b) (hp : 2 ≤ P)
      (R : Raw P (2^(D b P)) (Ω b P)), Ready hb hp R → 26 ≤ b →
      240*depthFactor (2^b) ≤ P → Orders.threshold b ≤ P →
      ∀ e, e < P → Window.PathBound (R.family.path e) 1 d (2^(D b P)) P := by
  obtain ⟨d,fit⟩ := denominator_exists 501 100
  refine ⟨d,fit.1,?_⟩
  intro b P hb hp R v large_b large big
  exact v.as_paths (v.capacity_general large_b large big fit) (by decide) (by simpa using fit.1)

#print axioms Ready.claim_A3_general
#print axioms Ready.claim_A3_average
#print axioms paths_general
end
end SharpFlow.Advice.Eliminate.Traversal
