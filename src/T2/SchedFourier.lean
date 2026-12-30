import T2.SchedEnergy
namespace FinalT2.Fourier
open FlowShop FlowShop.Game FlowShop.Game.Slice SharpFlow SharpFlow.Tests Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 960000
set_option synthInstance.maxSize 800

variable {E X Y L S I J : Type} [Fintype E] [Nonempty E] [Fintype Y]
  [Fintype X] [Fintype S] [Nonempty S] [Fintype I] [LinearOrder I] [Fintype J]
  [DecidableEq J] [DecidableEq Y] {P M : ℕ} [Fact P.Prime]

omit [Nonempty E] [Fintype X] [Fintype Y] [Fintype S] [Nonempty S] in
theorem incoming_mean (G : Projection E X Y L S) (y : Y) {T : Type} [Fintype T]
    (f : E → T → ℝ) :
    avg (fun v : Incoming G y × T => f v.1.val v.2) = ∑ e, G.inc y e * avg (f e) := by
  let F := fun e => avg (f e)
  have den : G.deg y = cardR (Incoming G y) := by
    unfold Projection.deg cardR Incoming
    rw [Fintype.card_subtype]
    have h (e) : ind (G.right e = y) = if G.right e = y then 1 else 0 := by
      by_cases h : G.right e = y <;> simp [ind,h]
    simp only [h,sum_boole]
  have eq : ∑ e, G.inc y e * F e =
      avg (fun e : Incoming G y => F e.val) := by
    have h (e) : G.inc y e * F e =
        (if G.right e = y then F e else 0)/cardR (Incoming G y) := by
      unfold Projection.inc
      rw [den]
      by_cases b : G.right e = y <;> simp [ind,b,div_eq_mul_inv,mul_comm]
    simp_rw [h]
    rw [←sum_div,←sum_filter,sum_subtype _ (p:=fun e => G.right e = y) (by simp)]
    rfl
  rw [eq,avg_prod,avg_flip (fun t (e : Incoming G y) => f e.val t)]

theorem joint (G : Projection E X Y L S) (B : G.Encoding (ZMod P) I J)
    (sound : G.Sound (1 / (P:ℝ)^2)) (mp : 0 < M)
    (g : Fin P → X → Fin P → Fin M → Seed (ZMod P) (Slot B.o) → ℝ)
    (mean : ∀ i x j w z, avg (fun b => g i x j w (b,z)) ≤ 8/9)
    (unit : ∀ i x j w t, 0 ≤ g i x j w t ∧ g i x j w t ≤ 1) :
    ∃ y u, ∀ i (pick : Incoming G y × Seed (ZMod P) (Slot B.o) → Fin P → Fin M),
      avg (fun v : Incoming G y × Seed (ZMod P) (Slot B.o) => ∑ j,
       smooth (move (W B.o (B.C (G.left v.1.val)) (B.idx v.1.val) u))
        (g i (G.left v.1.val) j (pick v j)) v.2) ≤
          P*(8/9 + Real.sqrt (3*M/(P:ℝ))) := by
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
  let U := fun e => W B.o (B.C (G.left e)) (B.idx e) u
  refine ⟨y,u,?_⟩
  intro i pick
  have budget : avg (fun v : Incoming G y × Seed (ZMod P) (Slot B.o) =>
      energy (g i (G.left v.1.val)) (U v.1.val) v.2) ≤ 3*(M:ℝ) := by
    rw [incoming_mean G y (fun e t => energy (g i (G.left e)) (U e) t)]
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
  let δ := Real.sqrt (3*M/(P:ℝ))
  have dp : 0 < δ := by unfold δ; positivity
  have sq : (P:ℝ)*δ^2 = 3*M := by
    unfold δ
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  have q := avg_mono (fun v : Incoming G y × Seed (ZMod P) (Slot B.o) =>
    window_point (g i (G.left v.1.val)) (U v.1.val) v.2 (mean i _) (pick v) δ dp.le)
  rw [avg_mul,avg_add,avg_const] at q
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*δ by positivity)
  exact q.trans ((add_le_add_left budget _).trans (by
    change _ ≤ 2*δ*(P*(8/9+δ))
    linarith only [sq]))

#print axioms joint
end
end FinalT2.Fourier
