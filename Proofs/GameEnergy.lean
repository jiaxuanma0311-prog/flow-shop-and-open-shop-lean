import GamePairs
import GameAverage

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

namespace Slice
variable {P M : ℕ} {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]
theorem rotate {D N H : Type} [Fintype D] [Fintype N] [Fintype H] (a : D → N → H → ℝ) :
    ∑ d, ∑ j, ∑ l, a d j l = ∑ j, ∑ l, ∑ d, a d j l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
variable (g : Fin P → Fin M → Seed K A → ℝ)

noncomputable def center (j : Fin P) (l : Fin M) (t : Seed K A) :=
  g j l t - (M:ℝ)/P

noncomputable def weight (d : A → K) := ∑ j, ∑ l,
  avg (fun b => component (center g j l) d b ^2)

theorem weight_nn (d : A → K) : 0 ≤ weight g d := by
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro l _
  exact (avg_const (U:=K) 0).symm.le.trans (avg_mono (fun _ => sq_nonneg _))

variable (mean : ∀ j l z, avg (fun b => g j l (b,z)) = (M:ℝ)/P)
omit [Fintype A] [DecidableEq A] in
include mean in
theorem centered (j l z) : avg (fun b => center g j l (b,z)) = 0 := by
  unfold center
  rw [avg_sub,mean,avg_const,sub_self]

include mean in
theorem weight_le (hp : 0 < P) (binary : ∀ j l t, g j l t ^2 = g j l t) :
    ∑ d, weight g d ≤ (M:ℝ)^2 := by
  have z (j l) : avg (g j l) = (M:ℝ)/P := by
    rw [avg_prod]
    simp_rw [mean,avg_const]
  have v (j l) : avg (fun t => center g j l t ^2) ≤ (M:ℝ)/P := by
    have e (t) : center g j l t ^2 = g j l t - (2*((M:ℝ)/P))*g j l t + ((M:ℝ)/P)^2 := by
      unfold center
      nlinarith [binary j l t]
    simp_rw [e]
    rw [avg_add,avg_sub,avg_mul,avg_const,z]
    nlinarith [sq_nonneg ((M:ℝ)/P)]
  unfold weight
  rw [rotate]
  have f (j l) := (parseval _ (centered g mean j l)).symm.le.trans (v j l)
  refine le_trans (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ => f j l))) ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have p : (0:ℝ) < P := Nat.cast_pos.mpr hp
  field_simp
  nlinarith

include mean in
theorem equation6 (W' : Submodule K (Row K A)) :
    avg (fun t => Window.energy (fun j l => smooth (move W') (g j l) t)) =
      ∑ d, weight g d * ind (orthogonal d W') := by
  have h (j l t) : smooth (move W') (g j l) t - (M:ℝ)/P =
      smooth (move W') (center g j l) t := by
    unfold smooth center
    rw [avg_sub,avg_const]
  unfold Window.energy weight
  simp_rw [h,avg_sum,Finset.sum_mul]
  rw [rotate (D:=A → K) (N:=Fin P) (H:=Fin M)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  exact eq6 _ _ (centered g mean j l)
#print axioms equation6
#print axioms weight_le
end Slice

end
end FlowShop.Game

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

namespace Projection
open Slice Window
variable {E X Y L S I J : Type} [Fintype E] [Nonempty E] [Fintype Y]
  [Fintype X] [Fintype S] [Nonempty S] [Fintype I] [LinearOrder I] [Fintype J]
  [DecidableEq J] {P M : ℕ} [Fact P.Prime]

theorem joint_window (G : Projection E X Y L S) (B : G.Encoding (ZMod P) I J)
    (sound : G.Sound (1 / (P:ℝ)^2)) (mp : 0 < M) (small : 256*M ≤ P)
    (g : Fin P → X → Fin P → Fin M → Seed (ZMod P) (Slot B.o) → ℝ)
    (mean : ∀ i x j l z, avg (fun b => g i x j l (b,z)) = (M:ℝ)/P)
    (binary : ∀ i x j l t, g i x j l t ^2 = g i x j l t) :
    ∃ y u, ∀ i, 3/4 ≤ ∑ e, G.inc y e * avg (fun t => ind (Good (fun j l =>
      smooth (move (W B.o (B.C (G.left e)) (B.idx e) u)) (g i (G.left e) j l) t))) := by
  exact G.good_pairs B sound mp small (fun i x => weight (g i x))
    (fun i x => weight_nn (g i x))
    (fun i x => weight_le _ (mean i x) (Fact.out : P.Prime).pos (binary i x))
    (fun i e u t j l => smooth (move (W B.o (B.C (G.left e)) (B.idx e) u))
      (g i (G.left e) j l) t)
    (fun i e u => (equation6 _ (mean i (G.left e)) _).le)
#print axioms joint_window
end Projection

end
end FlowShop.Game
