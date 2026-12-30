import T2.SchedFourier
import PaperLink.OrthogonalCoset
import PaperLink.OrthogonalPairs

/-! The first inequality of (6) uses the actual mass, including the
case of zero mass. The maximum is taken before averaging. -/
namespace PaperLink.Orthogonal
open FlowShop FlowShop.Game FlowShop.Game.Slice SharpFlow SharpFlow.Tests Finset
open FinalT2.Fourier
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 1200

theorem split {K A : Type} [Field K] [Fintype K] [Fintype A] [DecidableEq A]
    {P M : ℕ} (g : Fin P → Fin M → Seed K A → ℝ) (j w t) :
    g j w t = avg (fun b => g j w (b,t.2)) +
      ∑ d, component (FinalT2.Fourier.centered g j w) d (lin d t) := by
  rw [reconstruct _ (zero g j w)]
  unfold FinalT2.Fourier.centered
  ring

private theorem quad {p x b : ℝ} (hp : 0 < p)
    (h : ∀ δ : ℝ, 0 ≤ δ → 2*δ*x ≤ p*(2*δ*(8/9)+δ^2)+b) :
    x/p ≤ 8/9 + Real.sqrt (b/p) := by
  let δ := x/p - 8/9
  rw [← sub_le_iff_le_add']
  by_cases hδ : 0 ≤ δ
  · have eq : x = p*(δ+8/9) := by
      unfold δ
      rw [sub_add_cancel,mul_div_cancel₀ _ hp.ne']
    apply Real.le_sqrt_of_sq_le
    change δ^2 ≤ b/p
    rw [le_div_iff₀ hp]
    have q := h δ hδ
    rw [eq] at q
    calc
      δ ^ 2 * p = 2*δ*(p*(δ+8/9)) - p*(2*δ*(8/9)+δ^2) := by ring
      _ ≤ b := sub_le_iff_le_add'.mpr q
  · exact (le_of_not_ge hδ).trans (Real.sqrt_nonneg _)

def best {M : ℕ} (mp : 0 < M) (f : Fin M → ℝ) :=
  Finset.univ.sup' (show (Finset.univ : Finset (Fin M)).Nonempty from ⟨⟨0,mp⟩,mem_univ _⟩) f

theorem maximizer {M : ℕ} (mp : 0 < M) (f : Fin M → ℝ) : ∃ w, f w = best mp f := by
  have n : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0,mp⟩,mem_univ _⟩
  obtain ⟨w,hw,hw'⟩ := Finset.exists_max_image univ f n
  exact ⟨w,le_antisymm (le_sup' f hw) (sup'_le n f hw')⟩

variable {E X Y L S I J : Type} [Fintype E] [Nonempty E] [Fintype Y]
  [Fintype X] [Fintype S] [Nonempty S] [Fintype I] [LinearOrder I] [Fintype J]
  [DecidableEq J] [DecidableEq Y] {P M : ℕ} [Fact P.Prime]

theorem equation6 (G : Projection E X Y L S) (B : G.Encoding (ZMod P) I J)
    (sound : G.Sound (1 / (P:ℝ)^2)) (mp : 0 < M)
    (g : Fin P → X → Fin P → Fin M → Seed (ZMod P) (Slot B.o) → ℝ)
    (mean : ∀ i x j w z, avg (fun b => g i x j w (b,z)) ≤ 8/9)
    (unit : ∀ i x j w t, 0 ≤ g i x j w t ∧ g i x j w t ≤ 1) :
    ∃ y u, ∀ i,
      let U := fun e => W B.o (B.C (G.left e)) (B.idx e) u
      let mass := ∑ e, G.inc y e * ∑ d, mu (g i (G.left e)) d * ind (orthogonal d (U e))
      let total := avg (fun v : Incoming G y × Seed (ZMod P) (Slot B.o) => ∑ j,
        best mp (fun w => smooth (move (U v.1.val)) (g i (G.left v.1.val) j w) v.2))
      total / P ≤ 8/9 + Real.sqrt (mass / P) ∧
      8/9 + Real.sqrt (mass / P) ≤ 8/9 + Real.sqrt (3*M/(P:ℝ)) := by
  have hp : (0:ℝ) < P := Nat.cast_pos.mpr (Fact.out : P.Prime).pos
  have m : 0 < (P:ℝ)*M := mul_pos hp (Nat.cast_pos.mpr mp)
  let norm := fun i x d => mu (g i x) d / ((P:ℝ)*M)
  have n (i x d) : 0 ≤ norm i x d := div_nonneg (mu_nonneg _ _) m.le
  have z (i x) : ∑ d, norm i x d ≤ 1 := by
    unfold norm
    rw [← Finset.sum_div,div_le_iff₀ m,one_mul]
    exact mu_le _ (unit i x)
  obtain ⟨y,u,test⟩ := G.lemma4_uniform B sound norm n z
  letI : Nonempty (Incoming G y) := populated G y
  refine ⟨y,u,?_⟩
  intro i U mass total
  have massEq : mass = avg (fun v : Incoming G y × Seed (ZMod P) (Slot B.o) =>
      energy (g i (G.left v.1.val)) (U v.1.val) v.2) := by
    rw [incoming_mean G y (fun e t => energy (g i (G.left e)) (U e) t)]
    simp only [energy_eq,mass]
  constructor
  · apply quad hp
    intro δ hδ
    let f := fun (v : Incoming G y × Seed (ZMod P) (Slot B.o)) j w =>
      smooth (move (U v.1.val)) (g i (G.left v.1.val) j w) v.2
    choose pick hpick using (fun v j => maximizer mp (f v j))
    have q := avg_mono (fun v : Incoming G y × Seed (ZMod P) (Slot B.o) =>
      window_point (g i (G.left v.1.val)) (U v.1.val) v.2 (mean i _) (pick v) δ hδ)
    rw [avg_mul,avg_add,avg_const,← massEq] at q
    have e : total = avg (fun v => ∑ j, f v j (pick v j)) := by
      simp only [hpick]
      rfl
    rw [e]
    exact q
  · apply add_le_add_left
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hp.le
    rw [massEq, incoming_mean G y (fun e t => energy (g i (G.left e)) (U e) t)]
    have h := mul_le_mul_of_nonneg_right (test i) m.le
    rw [show (3/(P:ℝ))*(P*M) = 3*(M:ℝ) by field_simp; ring] at h
    refine le_trans ?_ h
    rw [sum_mul]
    apply sum_le_sum
    intro e _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (ind_nn _) (G.pos y).le)
    rw [energy_eq,sum_mul]
    apply sum_le_sum
    intro d _
    unfold norm
    rw [mul_right_comm _ _ ((P:ℝ)*M),div_mul_cancel₀ _ m.ne']

#print axioms equation6
end
end PaperLink.Orthogonal
