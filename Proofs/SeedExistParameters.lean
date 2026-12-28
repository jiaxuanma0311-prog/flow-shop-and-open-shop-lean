import SeedExistLength
import JointAppendix

namespace FlowShop.CurrentPaths.Joint.Family
open Forest Seed.Existence
noncomputable section

def D (b P : ℕ) := depthFactor (2^b)*P

theorem space {a P : ℕ} (ap : a ≤ P) (b : ℕ) : 4^a ≤ 2^(D b P) := by
  rw [show 4 = (2:ℕ)^2 by rfl,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (Nat.mul_le_mul_left _ ap)
    (Nat.mul_le_mul_right _ (by unfold depthFactor; omega))

def dyadic (b P : ℕ) (hb : 2 ≤ b) (hp : 2 ≤ P) : Config where
  β := 1/(2:ℝ)^b
  lo := by positivity
  hi := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast Nat.le_self_pow (show b ≠ 0 by omega) 2
  η := 1/(P:ℝ)^100
  nn := by positivity
  cap := by
    have h : 1 ≤ (P:ℝ)^100 := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < P by omega)
    exact one_div_le_one_div_of_le zero_lt_one h |>.trans_eq (by norm_num)

theorem dyadic_small (b P : ℕ) (hb : 2 ≤ b) (hp : 2 ≤ P) :
    (dyadic b P hb hp).η ≤ (2/(P:ℝ)^50)^2/2 := by
  change 1/(P:ℝ)^100 ≤ _
  rw [div_pow,←pow_mul,show 50*2 = 100 by rfl]
  have h : 0 < P := by omega
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity)]
  norm_num

/-- Supply all the numerical fields of the generator from the manuscript.
    The traversal, including its labels and raw output, is passed separately. -/
theorem instantiate_parameters {a b P : ℕ} {U : Type}
    (hb : 2 ≤ b) (hp : 2 ≤ P) (large : 240*depthFactor (2^b) ≤ P)
    (ha : 1 ≤ a) (ap : a ≤ P)
    (label : Word → Fin (2^(D b P)))
    (raw : ℕ → Fin (2^P.log2) → U → List ℕ) :
    ∃ g : Generator (2^(D b P)) (4^a) P (Fin (2^P.log2)) U,
      g.c = dyadic b P hb hp ∧ g.d = D b P ∧ g.index = Fin.val ∧
      g.block = (fun i => decide (i % P.log2 = 0)) ∧
      g.δ = 2/(P:ℝ)^50 ∧ g.label = label ∧ g.raw = raw g.j ∧
      g.j < 2*(2^b)*P ∧ (4:ℝ)^a/6 < cap g.c g.j ∧ cap g.c g.j ≤ (4:ℝ)^a/4 ∧
      (∀ i, cap g.c i ≤ (4:ℝ)^a/4 → i ≤ g.j) := by
  let c := dyadic b P hb hp
  have small : c.β ≤ 1/4 := by
    change 1/(2:ℝ)^b ≤ _
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  obtain ⟨j,jb,lo,hi,mx⟩ := Forest.budget (c:=c) (Forest.doubling (c:=c) (b:=b) rfl) small ha ap
  have hpp : 0 < P := by omega
  have hiK : 2^P.log2 ≤ P := Nat.log2_self_le hpp.ne'
  let g : Generator (2^(D b P)) (4^a) P (Fin (2^P.log2)) U := {
    c := c
    d := D b P
    j := j
    index := Fin.val
    block := fun i => decide (i % P.log2 = 0)
    label := label
    δ := 2/(P:ℝ)^50
    dp := by positivity
    small := dyadic_small _ _ hb hp
    err := fun k => Forest.error jb (k.isLt.trans_le hiK) large
    enough := by simpa using lo.le
    raw := raw j }
  exact ⟨g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,jb,lo,hi,mx⟩

#print axioms instantiate_parameters
end
end FlowShop.CurrentPaths.Joint.Family
