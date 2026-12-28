import JointGridOrder
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset Records
noncomputable section
variable {J T D : ℕ}
theorem exact_index (D : ℕ) (i : Fin (2^D)) :
    (uniform D []).E (fun w => if index D w = i then 1 else 0) = 1 / ((2^D:ℕ):ℝ) := by
  have h : ∑ i : Fin (2^D),
      (uniform D []).E (fun w => if index D w = i then 1 else 0) = 1 := by
    rw [Law.interchange];simp
  have all : ∑ _ : Fin (2^D), 1 / ((2^D:ℕ):ℝ) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,div_self (by positivity)]
  refine le_antisymm (index_uniform _ _) ?_
  by_contra! lt
  have s := sum_lt_sum (s:=univ) (fun j _ => index_uniform D j) ⟨i,mem_univ _,lt⟩
  rw [h,all] at s
  exact lt_irrefl _ s

theorem grid_uniform (D : ℕ) (f : Fin (2^D) → ℝ) :
    (2:ℝ)^D * (uniform D []).E (fun x => f (index D x)) = ∑ i, f i := by
  let a := fun i (x : Word) => f i * (if index D x = i then (1:ℝ) else 0)
  have e : (fun x => f (index D x)) = fun x => ∑ i, a i x := by
    funext; simp [a]
  rw [e,← Law.interchange,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold a
  rw [Law.scale,exact_index,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem entire (D : ℕ) (p : Weights (2^D) T) :
    grid (index D) D [] univ p = ∑ i, p i := by
  rw [Fintype.sum_prod_type]
  exact grid_uniform D (fun x => ∑ t, p (x,t))

theorem position (d : ℕ) (w : Word) (hw : w.length+d = D)
    (i : (uniform d w).Ω) :
    idx w*2^d ≤ (index D ((uniform d w).read i)).val ∧
      (index D ((uniform d w).read i)).val < (idx w+1)*2^d := by
  have e := interval d w i
  have lt : idx ((uniform d w).read i) < 2^D := e.2.trans_le (by
    rw [← hw,pow_add]
    exact Nat.mul_le_mul_right _ (below w))
  simpa only [index,Nat.mod_eq_of_lt lt] using e

def Balanced (D : ℕ) (z : Word → ℝ) (d : ℕ) (w : Word) :=
  ∀ i : Fin (2^D), (uniform d w).E
    (fun u => if index D u = i then z u else 0) = 0

theorem subbalance (z : Word → ℝ) {w : Word} {d : ℕ} (hw : w.length+(d+1) = D)
    (good : Balanced D z (d+1) w) (b : Bool) :
    Balanced D z d (w++[b]) := by
  intro i
  have h := good i
  rw [uniform,fairE] at h
  have avoid (l : Bool) (out : i.val < idx (w++[l])*2^d ∨ (idx (w++[l])+1)*2^d ≤ i.val) :
      (uniform d (w++[l])).E (fun u => if index D u = i then z u else 0) = 0 := by
    apply sum_eq_zero
    intro r _
    have a := position d (w++[l]) (D:=D) (by simp;omega) r
    dsimp only
    rw [if_neg (by intro e; rw [e] at a;omega : index D ((uniform d (w++[l])).read r) ≠ i),mul_zero]
  by_cases e : i.val < (2*idx w+1)*2^d
  · have right := avoid true (Or.inl (by simpa [idx_append] using e))
    cases b <;> linarith
  · have left := avoid false (Or.inr (by simpa [idx_append] using le_of_not_gt e))
    cases b <;> linarith

theorem at_prefix (z : Word → ℝ) (initial : Balanced D z D [])
    (w : Word) (d : ℕ) (hw : w.length+d = D) : (uniform d w).E z = 0 := by
  have h (v : Word) (r : ℕ) (hv : v.length+r = D) : Balanced D z r v := by
    induction v using List.reverseRecOn generalizing r with
    | nil => simpa [show r = D by simpa using hv] using initial
    | append_singleton v i ih =>
      have b : v.length+(r+1) = D := by simp at hv;omega
      exact subbalance z b (ih _ b) i
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => h w d hw i)
  rw [Law.interchange] at eq
  simpa using eq
end
end FlowShop.CurrentPaths.Joint.Orders
