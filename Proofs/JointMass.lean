import JointForest
namespace FlowShop.CurrentPaths.Joint
open Finset Real
noncomputable section
variable {X : Type} {T : ℕ} {s δ : ℝ}

namespace Trace
def done (u : Trace X T) : ℝ := if u.out.val < T+1 then 1 else 0
def readAt (e : Tick X T) : ℝ := if e.b.val < T+1 then 1 else 0
def surviving (u : Trace X T) : ℝ := u.count readAt

theorem credit {step : X → Clock T → Clock T} {t : Clock T} {u : Trace X T}
    (v : Valid step t u) (sp : 0 < s) :
    done u ≤ exp (-(3/s)*u.gross) + 3/s*(surviving u + lost u) := by
  have z : 0 ≤ surviving u := by
    apply List.sum_nonneg
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold readAt
    split <;> norm_num
  unfold done
  split
  · next h =>
    have ok : surviving u = u.size := by
      have e : u.book.map readAt = u.book.map (fun _ => (1:ℝ)) := by
        apply List.map_congr_left
        intro i hi
        exact if_pos (Nat.lt_of_le_of_lt (v.tick i hi).2.2 h)
      simp [surviving,count,e,size]
    rw [ok,lost]
    linarith [add_one_le_exp (-(3/s)*u.gross)]
  · exact add_nonneg (exp_pos _).le
      (mul_nonneg (by positivity) (add_nonneg z (sub_nonneg.mpr v.bounded)))
end Trace

namespace Forest
open Trace
variable {c : Config}
def traverse (roots : Law (Tree c X s)) (step : X → Clock T → Clock T) (t : Clock T) :=
  roots.bind (fun tr => Tree.run step tr t)

theorem valid {step : X → Clock T → Clock T} (adv : ∀ x t, t ≤ step x t)
    (roots : Law (Tree c X s)) (t : Clock T) : ValidLaw step t (traverse roots step t) := by
  rintro ⟨i,j⟩
  exact Tree.valid step adv (roots.read i) t j

theorem good_mass (roots : Law (Tree c X s)) (step : X → Clock T → Clock T)
    (adv : ∀ x t, t ≤ step x t) (t : Clock T) (sp : 0 < s)
    (dp : 0 < δ) (small : c.η ≤ δ^2/2)
    (budget : roots.E (fun tr => tr.cutFraction+tr.depth*δ) ≤ 1/60)
    (pass : 9/20 ≤ (traverse roots step t).E done) :
    1/20 ≤ (traverse roots step t).E Trace.surviving / s := by
  let p := traverse roots step t
  have z : p.E (fun u => exp (-(3/s)*u.gross)) ≤ 1/4 := by
    unfold p traverse
    rw [Law.bindE]
    refine (roots.mono (g:=fun _ => 1/(1+(3/s)*s)) (fun i =>
      (Tree.stats step (roots.read i) t).laplace (3/s) (by positivity))).trans ?_
    rw [Law.constE,div_mul_cancel₀ _ sp.ne']
    norm_num
  have e : p.E lost ≤ s*(1/60) := by
    unfold p traverse
    rw [Law.bindE]
    refine (roots.mono (g:=fun tr => s*(tr.cutFraction+tr.depth*δ))
      (fun i => Tree.loss step adv (roots.read i) t dp small)).trans ?_
    rw [Law.scale]
    exact mul_le_mul_of_nonneg_left budget sp.le
  have a := pass.trans (p.mono (g:=fun u => exp (-(3/s)*u.gross) + 3/s*(u.surviving + u.lost)) (fun i => credit (valid adv roots t i) sp))
  rw [Law.plus,Law.scale,Law.plus] at a
  have b : 9/20 ≤ 1/4 + 3/s*(p.E Trace.surviving+s*(1/60)) :=
    a.trans (add_le_add z (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) (by positivity)))
  have v := mul_le_mul_of_nonneg_left b sp.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ sp.ne'] at v
  change 1/20 ≤ p.E Trace.surviving / s
  apply (le_div_iff₀ sp).mpr
  linarith

theorem claimA2 (c : Config) (block : ℕ → Bool) (d k j : ℕ)
    (step : Word → Clock T → Clock T) (adv : ∀ x t, t ≤ step x t)
    (t : Clock T) (dp : 0 < δ) (small : c.η ≤ δ^2/2)
    (err : tail d (j+k)+d*δ ≤ 1/60)
    (pass : 9/20 ≤ (traverse (choose c block j d k []) step t).E done) :
    1/20 ≤ (traverse (choose c block j d k []) step t).E Trace.surviving / cap c j :=
  good_mass _ step adv t (positive c j) dp small
    ((loss_budget block c d k j [] dp).trans err) pass
end Forest
end
end FlowShop.CurrentPaths.Joint

