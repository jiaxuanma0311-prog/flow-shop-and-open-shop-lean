import JobShop.Yes
import JobShop.No

namespace JS.Route
open Finset Overlap
variable {m g A D q R L : ℕ} {η : ℝ}

theorem spare (hη : 0 < η) (h1 : η ≤ 1) (hg : 0 < g)
    (hr : 4*(m:ℝ)*g ≤ η*R) (hR : 1 ≤ R) (c : Fin q) :
    (R:ℝ)^c.val * (6*(m:ℝ)*m) ≤ η*(R:ℝ)^(q+1) := by
  have h : 4*(m:ℝ) ≤ η*R := by
    have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
    exact (le_mul_of_one_le_right (by positivity) hg').trans hr
  have z : 2*(m:ℝ) ≤ R := by nlinarith
  have b : 6*(m:ℝ)*m ≤ η*R^2 := by
    nlinarith [mul_le_mul h z (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (R:ℝ)^c.val)).trans
  rw [← mul_assoc,mul_comm _ η,mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hR) (by omega)) hη.le

theorem round_time (hη : 0 < η) (h1 : η ≤ 1) (hg : 0 < g)
    (hr : 4*(m:ℝ)*g ≤ η*R) (hR : 1 ≤ R) :
    (span m R q : ℝ) ≤ (1+η/2)*q*(R:ℝ)^(q+1) := by
  have each (c : Fin q) : ((R^c.val * width m R q c : ℕ) : ℝ) ≤
      (1+η/2)*(R:ℝ)^(q+1) := by
    have a := spare hη h1 hg hr hR c
    have b := congrArg Nat.cast (work R c) (α:=ℕ) (β:=ℝ)
    unfold width
    push_cast at b ⊢
    nlinarith only [a,b]
  unfold span
  rw [Nat.cast_sum]
  apply (sum_le_sum (s:=univ) (fun c _ => each c)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem yes_time (hη : 0 < η) (h1 : η ≤ 1) (hg : 0 < g)
    (hr : 4*(m:ℝ)*g ≤ η*R) (hR : 1 ≤ R) (hl : (L:ℝ) ≤ (1+η)*D) :
    ((L*A*g^2*span m R q : ℕ) : ℝ) ≤ (1+2*η)*target D A g q R := by
  unfold target
  push_cast
  have h := mul_le_mul hl (round_time (q:=q) hη h1 hg hr hR) (by positivity) (by positivity)
  have u : (1+η)*(1+η/2) ≤ 1+2*η := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right u (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (A:ℝ)*g^2)]

theorem probe_budget (hη : 0 < η) (h1 : η ≤ 1) (hg : 0 < g)
    (hr : 4*(m:ℝ)*g ≤ η*R) (hR : 1 ≤ R) (hq : 0 < q) :
    2*(m:ℝ)^2*D*A*g^2*q*R^(q-1) ≤ η*target D A g q R := by
  have h := spare hη h1 hg hr hR (⟨q-1,by omega⟩ : Fin q)
  dsimp at h
  unfold target
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (D:ℝ)*A*g^2*q),
    show 0 ≤ (m:ℝ)^2*D*A*g^2*q*R^(q-1) by positivity]

variable {J T : Type} [Fintype J]
def unary (X : System J T D A g q m) (R : ℕ) :=
  ∑ j, ∑ u : Block D A g q R, ∑ b, ∑ i, dur X j u b i

theorem unary_bound (X : System J T D A g q m) (hJ : Fintype.card J = m*g)
    (hη : 0 < η) (h1 : η ≤ 1) (hg : 0 < g)
    (hr : 4*(m:ℝ)*g ≤ η*R) (hR : 1 ≤ R) (hq : 0 < q) :
    (unary X R : ℝ) ≤ (m+η)*target D A g q R := by
  have block (j : J) (u : Block D A g q R) :
      (∑ b, ∑ i, dur X j u b i) ≤ len R q u.2.1 + 2*m := by
    rw [Fintype.sum_bool]
    have v : (∑ i, dur X j u true i) ≤
        ∑ i : Fin m, ((if i = mach X j u then len R q u.2.1 else 0)+1) := by
      apply sum_le_sum
      intro i _
      simp only [dur,true_and]
      split <;> omega
    rw [sum_add_distrib] at v
    simp only [sum_ite_eq',mem_univ,↓reduceIte,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at v
    simp only [show ∀ i, dur X j u false i = 1 from fun i => by simp [dur],
      sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  have num : Fintype.card (Letter q R) ≤ q*R^(q-1) := by
    rw [repetitions]
    simpa using sum_le_sum (s:=univ) (fun c : Fin q => fun _ =>
      Nat.pow_le_pow_right hR (show c.val ≤ q-1 by omega))
  have w : unary X R ≤ m*target D A g q R + 2*m^2*D*A*g^2*q*R^(q-1) := by
    apply (sum_le_sum (s:=univ) (fun j _ => sum_le_sum (s:=univ) (fun u _ => block j u))).trans
    simp only [sum_add_distrib,volume,sum_const,card_univ,hJ,smul_eq_mul,Block,Rec,
      Fintype.card_prod,Fintype.card_fin,target]
    nlinarith only [Nat.mul_le_mul_left (2*m^2*D*A*g^2) num]
  apply (Nat.cast_le (α:=ℝ) |>.mpr w).trans
  push_cast
  rw [add_mul]
  exact add_le_add le_rfl (probe_budget hη h1 hg hr hR hq)
end JS.Route
