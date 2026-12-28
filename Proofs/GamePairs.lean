import GameUniform

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

namespace Window
variable {P M : ℕ}
def energy (g : Fin P → Fin M → ℝ) :=
  ∑ j, ∑ l, (g j l - (M:ℝ)/P)^2

def Good (g : Fin P → Fin M → ℝ) :=
  ∀ pick : Fin P → Fin M, ∑ j, g j (pick j) ≤ (P:ℝ) / 8

theorem pointwise (hp : 0 < P) (small : 256*M ≤ P) (g : Fin P → Fin M → ℝ) :
    1 - (128 / (P:ℝ)) * energy g ≤ ind (Good g) := by
  have p : (0:ℝ) < P := Nat.cast_pos.mpr hp
  have m : (256:ℝ)*M ≤ P := by exact_mod_cast small
  by_cases h : Good g
  · have nn : 0 ≤ energy g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show ind (Good g) = 1 by simp [ind,h]]
    exact sub_le_self _ (mul_nonneg (div_nonneg (by norm_num) p.le) nn)
  · unfold Good at h
    push_neg at h
    obtain ⟨pick,big⟩ := h
    have lo (j : Fin P) : g j (pick j) ≤ ((M:ℝ)/P+1/32) +
        8 * ∑ l, (g j l - (M:ℝ)/P)^2 := by
      have a := Finset.single_le_sum (f:=fun l => (g j l - (M:ℝ)/P)^2)
        (fun l _ => sq_nonneg _) (Finset.mem_univ (pick j))
      nlinarith [sq_nonneg (g j (pick j) - (M:ℝ)/P - 1/16)]
    have z := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => lo j)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_add, mul_div_cancel₀ _ p.ne'] at z
    have b : (P:ℝ) ≤ 128 * energy g := by unfold energy; linarith
    refine le_trans ?_ (ind_nn _)
    rw [sub_nonpos,div_mul_eq_mul_div,le_div_iff₀ p,one_mul]
    exact b

variable {E T : Type} [Fintype E] [Fintype T] [Nonempty T]

theorem good_fraction (hp : 0 < P) (small : 256*M ≤ P)
    (p : E → ℝ) (pos : ∀ e, 0 ≤ p e) (one : ∑ e, p e = 1)
    (g : E → T → Fin P → Fin M → ℝ)
    (budget : ∑ e, p e * avg (fun t => energy (g e t)) ≤ 3 / (P:ℝ) * M^2) :
    3/4 ≤ ∑ e, p e * avg (fun t => ind (Good (g e t))) := by
  have h : (0:ℝ) < P := Nat.cast_pos.mpr hp
  have m : (256:ℝ)*M ≤ P := by exact_mod_cast small
  have a : 128/(P:ℝ) * (3 / (P:ℝ) * M^2) ≤ 1/4 := by
    have mm := pow_le_pow_left₀ (show (0:ℝ) ≤ 256*M from mul_nonneg (by norm_num) (Nat.cast_nonneg _)) m 2
    field_simp
    rw [div_le_div_iff₀ (mul_pos h h) (by norm_num)]
    nlinarith [sq_nonneg (M:ℝ)]
  have z := le_trans (mul_le_mul_of_nonneg_left budget
    (show (0:ℝ) ≤ 128/P from div_nonneg (by norm_num) h.le)) a
  calc
    _ ≤ 1 - (128/(P:ℝ)) * (∑ e, p e * avg (fun t => energy (g e t))) := by linarith
    _ = ∑ e, p e * (1 - (128/(P:ℝ)) * avg (fun t => energy (g e t))) := by
      simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,one,mul_left_comm (p _) (128/(P:ℝ)),
        ← Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (pos e)
      have b := avg_mono (fun t => pointwise hp small (g e t))
      rw [avg_sub,avg_const,avg_mul] at b
      exact b

end Window

namespace Projection
open Window
variable {E X Y L S I J T : Type} [Fintype E] [Nonempty E] [Fintype Y]
  [Fintype X] [Fintype S] [Nonempty S] [Fintype I] [LinearOrder I] [Fintype J]
  [DecidableEq J] [Fintype T] [Nonempty T] {P M : ℕ} [Fact P.Prime]

theorem good_pairs (G : Projection E X Y L S) (B : G.Encoding (ZMod P) I J)
    (sound : G.Sound (1 / (P:ℝ)^2)) (mp : 0 < M) (small : 256*M ≤ P)
    (mu : Fin P → X → (Slot B.o → ZMod P) → ℝ)
    (hn : ∀ i x d, 0 ≤ mu i x d) (hm : ∀ i x, ∑ d, mu i x d ≤ (M:ℝ)^2)
    (g : Fin P → E → Seed (ZMod P) J → T → Fin P → Fin M → ℝ)
    (eq6 : ∀ i e u, avg (fun t => energy (g i e u t)) ≤
      ∑ d, mu i (G.left e) d * ind (orthogonal d (W B.o (B.C (G.left e)) (B.idx e) u))) :
    ∃ y u, ∀ i, 3/4 ≤ ∑ e, G.inc y e * avg (fun t => ind (Good (g i e u t))) := by
  have m := pow_pos (Nat.cast_pos.mpr mp : (0:ℝ) < M) 2
  let norm (i : Fin P) (x : X) (d : Slot B.o → ZMod P) := mu i x d / (M:ℝ)^2
  have n (i x d) : 0 ≤ norm i x d := div_nonneg (hn _ _ _) m.le
  have z (i x) : ∑ d, norm i x d ≤ 1 := by
    unfold norm
    rw [← Finset.sum_div,div_le_iff₀ m,one_mul]
    exact hm _ _
  obtain ⟨y,u,test⟩ := G.lemma4_uniform B sound norm n z
  refine ⟨y,u,fun i => good_fraction (Fact.out : P.Prime).pos small (G.inc y)
    (fun e => div_nonneg (ind_nn _) (G.pos y).le) (G.inc_total y) (fun e => g i e u) ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (test i) m.le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (eq6 i e u) ?_) (div_nonneg (ind_nn _) (G.pos y).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d _
  unfold norm
  rw [mul_right_comm, div_mul_cancel₀ _ m.ne']

#print axioms good_pairs
end Projection

end
end FlowShop.Game
