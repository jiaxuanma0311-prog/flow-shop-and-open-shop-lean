import PathWorkCode
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample
open Joint.Endpoints Joint.Orders Joint.Table Joint.Survival
open Reveal Finset Real
open scoped Classical
noncomputable section

variable {b P : ℕ} {hp : 2 ≤ P} {hb : 2 ≤ b}
    {R : Raw P (2^(D b P)) (Ω b P)}


set_option maxHeartbeats 1000000
/-- JointGeneral.Ready.dyadic_scales with an arbitrary path and seed
    numbering. Its proof only needs the cardinality of the good indices.
    This version avoids choosing an extension of the raw output. -/
theorem Ready.enumerated_scales {Z : Type} (v : Ready hb hp R) (large_b : 26 ≤ b)
    (large : 240*depthFactor (2^b) ≤ P) (big : Orders.threshold b ≤ P)
    (e : ℕ) (he : e < P) (path : Z → Fin (Window.lengthAt P e) → ℕ)
    (split : R.I × R.U ≃ Z) (A : Finset (ℕ × ℕ))
    (short : (A.card:ℝ)/(↑(2^(D b P):ℕ):ℝ) < Forest.cap (R.gen e he).c (R.gen e he).j)
    (many : (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A path split)) :
    let g := R.gen e he
    ∃ E : Scales (fun k : Good A path split => g.sample A k.val)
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
  let K := Good A path split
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


theorem Ready.explicit_data {Z : Type} [Fintype Z] {d : ℕ}
    (v : Ready hb hp R) (large_b : 26 ≤ b)
    (large : 240*depthFactor (2^b) ≤ P) (big : Orders.threshold b ≤ P)
    (fit : Fits 501 100 d) (paths : SharpFlow.Tests.Family P Z)
    (split : R.I × R.U ≃ Z)
    (size : paths.size = 2^D b P)
    (inserted : ∀ e he i u, ((R.gen e he).raw i u).length ≤ Window.lengthAt P e →
      ((R.gen e he).raw i u).Sublist (List.ofFn (paths.path e (split (i,u))))) :
    FamilyData paths 1 d := by
  intro e he
  rw [size]
  refine ⟨R.I,R.U,R.ki,R.kn,R.ui,R.un,
    ⟨⟨split,R.gen e he,inserted e he,v.short e he,fun A _ k =>
      Classical.choice (v.align e he A k.val),?_⟩⟩⟩
  intro A _ short many
  obtain ⟨E,le⟩ := v.enumerated_scales large_b large big e he (paths.path e) split A short many
  refine ⟨E,?_⟩
  rw [Nat.cast_one,one_mul]
  apply fit.2.trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [le])) (Nat.cast_nonneg _)
end
end SharpFlow.Advice.Eliminate.Traversal
