import RouteCodes

namespace SharpFlow.Tests
open Finset FlowShop FlowShop.Game
open scoped Classical
noncomputable section

variable {E X Y H S I J T Ω Z U : Type}
  {n t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J]
  [DecidableEq J] [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X]
  [Fintype Y] [Fintype S] [Nonempty S]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  (lines : ℕ → X → ℕ → (Slot B.o → ZMod (t+1)) → ℕ)
  (a : Choices n (t+1)) (all : a.fullSpectrum)
  (path : ∀ e, Ω → Fin (Window.lengthAt (t+1) e) → ℕ)

variable [AddCommGroup T] (R : ∀ u e, T →+ space G B u e)
variable [Fintype Ω] [Nonempty Ω] [Fintype T] [Fintype Z] [Nonempty Z] [Fintype U]

/- Soundness for the raw job choices. The game is sampled with its
    true incoming multiplicities. No schedule-specific passing sets,
    target densities, interval times or blocking estimates are inputs. -/
set_option maxHeartbeats 850000 in
theorem sound
    (small : G.Sound (1 / ((t+1:ℕ):ℝ)^2)) (onto : ∀ u e, Function.Surjective (R u e))
    (inner : T × Ω → Z → T × Ω)
    (outer : ∀ y, Base G B y × Paths (T × Ω) Z t → U →
      Base G B y × Paths (T × Ω) Z t)
    (imix : Walk.Mixing (Walk.transition inner) (1/32))
    (omix : ∀ y, letI : Nonempty (Incoming G y) := populated G y
      Walk.Mixing (Walk.transition (outer y)) (1/32))
    (jobs : ∀ y u, a.represents inner (outer y) path (code G B lines R y u))
    {p d C : ℕ} {s : Grid} (big : 512 ≤ t+1)
    (hj : 0 < a.J) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (path e) p d a.J (t+1))
    (inc : ∀ e, e < t+1 → ∀ w, StrictMono (path e w))
    (run : Compose.Schedule (a.routes all).matrix s a.count n C) :
    p*(t+1)^3*volume a.count n (t+1) < (4*d*512^2)*C := by
  let M := (t+1)/256
  let V := volume a.count n (t+1)
  let L := p*M*V
  let D := 4*d
  have hd : 0 < D := by unfold D; omega
  have hm : 0 < M := by unfold M; omega
  have len : 0 < L := Nat.mul_pos (Nat.mul_pos hp hm)
    (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  have size : 256*M ≤ t+1 := by unfold M; omega
  obtain ⟨cover⟩ := a.padding all path run hj hp ratio (show M ≤ t+1 by omega) bound inc
  let f := fun i x k (w : Fin M) (z : Start G B) =>
    cover.bit (lines i x k z.2) (i*(M*L)+w.val*L) (-z.1).val
  obtain ⟨y,u,h⟩ := G.joint_window B small hm size
    (fun i x k w => f i.val x k.val w)
    (fun i x k w z => cover.mean (lines i.val x k.val z) (i.val*(M*L)+w.val*L))
    (fun i x k w z => cover.binary (lines i.val x k.val z.2) (i.val*(M*L)+w.val*L) (-z.1).val)
  letI : Nonempty (Incoming G y) := populated G y
  let smooth := fun i (v : Base G B y) k (w : Fin M) =>
    Slice.smooth (Slice.move (space G B u v.1.val)) (f i (G.left v.1.val) k w) v.2
  let good := fun i => univ.filter (fun v : Base G B y =>
    Game.Window.Good (P:=t+1) (fun k => smooth i v k.val))
  have many (i) (hi : i < t+1) : 3/4 ≤ freq (good i) := by
    have m := h ⟨i,hi⟩
    rw [incoming] at m
    exact m
  have nn (i v k w) : 0 ≤ smooth i v k w :=
    (avg_const 0).symm.le.trans (avg_mono fun _ => ind_nn _)
  obtain ⟨best,nn',maximal,low⟩ := choose_best (P:=t+1) hm smooth nn
  let pass := a.token all path (code G B lines R y u) s D M L
  have mass (i : ℕ) (v : Base G B y) (k w : ℕ) (hw : w < M) :
      Walk.density (pass i v k w) ≤ 7/8 + best i v k/8 := by
    have z := cover.marginal (space G B u v.1.val) (R u v.1.val) (onto _ _)
      (lines i (G.left v.1.val) k) (i*(M*L)+w*L) v.2
    refine le_trans ?_ (add_le_add le_rfl
      (div_le_div_of_nonneg_right (maximal i v k ⟨w,hw⟩) (by norm_num : (0:ℝ) ≤ 8)))
    have eg : Walk.density (pass i v k w) =
        avg (fun tw : T × Ω =>
          let c := code G B lines R y u i v k tw
          ind (a.passes all path s c.1 D (i*(M*L)+w*L) L c.2.1 c.2.2)) := by
      simp only [Walk.density,Walk.avg,Walk.indicator,pass,Choices.token,decide_eq_true_eq,avg,
        cardR,ind]
    rw [eg]
    dsimp only [code,smooth,f,D,L,V] at z ⊢
    exact z
  obtain ⟨x,word,miss⟩ := Choices.avoid inner (outer y) imix (omix y) len size hm good many
    pass best nn' (fun i _ v hv => low i v (mem_filter.mp hv).2)
    (fun i _ v _ k _ w hw => mass i v k w hw)
  have forced := a.forced all inner (outer y) path (code G B lines R y u) hd run
    (jobs y u) x word miss
  have le : t+1 ≤ 512*M := by unfold M; omega
  calc
    _ = (t+1)*(p*(t+1)^2*V) := by dsimp only [V]; ring
    _ ≤ (t+1)*(p*(512*M)^2*V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)))
    _ = 512^2*((t+1)*(M*L)) := by unfold L; ring
    _ < 512^2*(D*C) := Nat.mul_lt_mul_of_pos_left forced (by decide)
    _ = _ := by unfold D; ring
end
end SharpFlow.Tests

