import T2.SchedHit
import T2.SchedPass
import T2.SchedFourier

namespace FinalT2
open Finset FlowShop FlowShop.Game SharpFlow SharpFlow.Tests
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2048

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

/-- Full direct soundness at the frozen deadlines. A job is extracted
from the previously enumerated outer walks for the common test. -/
theorem direct_sound
    (small : G.Sound (1 / ((t+1:ℕ):ℝ)^2)) (onto : ∀ u e, Function.Surjective (R u e))
    (inner : T × Ω → Z → T × Ω)
    (outer : ∀ y, Base G B y × Paths (T × Ω) Z t → U →
      Base G B y × Paths (T × Ω) Z t)
    (imix : Walk.Mixing (Walk.transition inner) (1/32))
    (omix : ∀ y, letI : Nonempty (Incoming G y) := populated G y
      Walk.Mixing (Walk.transition (outer y)) (1/32))
    (jobs : ∀ y u, a.represents inner (outer y) path (code G B lines R y u))
    {p d C : ℕ} {s : Grid} (big : 2^18 ≤ t+1)
    (hj : 0 < a.J) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (path e) p d a.J (t+1))
    (inc : ∀ e, e < t+1 → ∀ w, StrictMono (path e w))
    (run : Compose.Schedule (a.routes all).matrix s a.count n C) :
    p*(t+1)^2*((t+1)/2^18)*volume a.count n (t+1) < 48*d*C := by
  let M := (t+1)/2^18
  let V := volume a.count n (t+1)
  let L := p*(t+1)*V
  let D := 48*d
  have hd : 0 < D := by unfold D; omega
  have hm : 0 < M := by unfold M; omega
  have size : 2^18*M ≤ t+1 := by unfold M; omega
  let f := fun i x k (w : Fin M) (z : Start G B) =>
    avg (fun ω => ind (a.passes all path s (lines i x k z.2) D
      (i*(M*L)+w.val*L) L (-z.1).val ω))
  have unit (i x k w z) : 0 ≤ f i x k w z ∧ f i x k w z ≤ 1 := by
    exact ⟨(avg_const (U:=Ω) 0).symm.le.trans (avg_mono fun _ => ind_nn _),
      (avg_mono fun _ => ind_le _).trans (avg_const _).le⟩
  obtain ⟨y,u,h⟩ := Fourier.joint G B small hm
    (fun i x k w => f i.val x k.val w)
    (fun i x k w z => a.lemma5_integral all path run hj hp ratio bound inc
      (lines i.val x k.val z) (i.val*(M*L)+w.val*L))
    (fun i x k => unit i.val x k.val)
  letI : Nonempty (Incoming G y) := populated G y
  letI : Nonempty (Fin M) := ⟨⟨0,hm⟩⟩
  let smooth := fun i (v : Base G B y) k (w : Fin M) =>
    Slice.smooth (Slice.move (space G B u v.1.val)) (f i (G.left v.1.val) k w) v.2
  have mx (i v k) := exists_max_image (univ : Finset (Fin M)) (smooth i v k) univ_nonempty
  let pick := fun i v k => (mx i v k).choose
  let best := fun i v k => smooth i v k (pick i v k)
  have nn (i v k) : 0 ≤ best i v k :=
    (avg_const 0).symm.le.trans (avg_mono fun _ => (unit _ _ _ _ _).1)
  have energy (i : ℕ) (hi : i < t+1) :
      avg (fun v => ∑ j ∈ range (t+1), best i v j) ≤
        ((t+1:ℕ):ℝ)*(8/9+1/256) := by
    have a1 : (2:ℝ)^18*M ≤ ((t+1:ℕ):ℝ) := by exact_mod_cast size
    have a2 : (0:ℝ) < ((t+1:ℕ):ℝ) := by positivity
    have b : Real.sqrt (3*M/((t+1:ℕ):ℝ)) ≤ 1/256 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num,(div_le_iff₀ a2).mpr (by linarith only [a1,Nat.cast_nonneg (α:=ℝ) M])⟩
    have eq (v) : (∑ j ∈ range (t+1), best i v j) = ∑ j : Fin (t+1), best i v j.val :=
      (Fin.sum_univ_eq_sum_range (fun j => best i v j) _).symm
    simp_rw [eq]
    exact (h ⟨i,hi⟩ (fun v j => pick i v j.val)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left b _) a2.le)
  let pass := a.token all path (code G B lines R y u) s D M L
  have mass (i : ℕ) (v : Base G B y) (k : ℕ) (_ : k < t+1) (w : ℕ) (hw : w < M) :
      Walk.density (pass i v k w) ≤ best i v k := by
    refine le_trans ?_ ((mx i v k).choose_spec.2 ⟨w,hw⟩ (mem_univ _))
    have eg : Walk.density (pass i v k w) =
        avg (fun tw : T × Ω =>
          let c := code G B lines R y u i v k tw
          ind (a.passes all path s c.1 D (i*(M*L)+w*L) L c.2.1 c.2.2)) := by
      simp only [Walk.density,Walk.avg,Walk.indicator,pass,Choices.token,decide_eq_true_eq,avg,
        cardR,ind]
    rw [eg,avg_prod]
    let sample := fun t => v.2 + Slice.move (space G B u v.1.val) (R u v.1.val t)
    rw [avg_flip (fun ω t =>
        let c := code G B lines R y u i v k (t,ω)
        ind (a.passes all path s c.1 D (i*(M*L)+w*L) L c.2.1 c.2.2))]
    change avg (fun t => f i (G.left v.1.val) k ⟨w,hw⟩ (sample t)) ≤ _
    exact (push_uniform (R u v.1.val) (onto _ _) (fun w' =>
      f i (G.left v.1.val) k ⟨w,hw⟩ (v.2 + Slice.move (space G B u v.1.val) w'))).le
  obtain ⟨x,word,miss⟩ := Counter.avoid inner (L:=L) size (outer y) imix (omix y)
    pass best nn mass energy
  have forced := a.forced all inner (outer y) path (code G B lines R y u) hd run
    (jobs y u) x word miss
  apply lt_of_eq_of_lt _ forced
  dsimp only [M,L,V]
  ring

#print axioms direct_sound
end
end FinalT2
