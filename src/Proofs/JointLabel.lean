import JointPotentialStart
namespace FlowShop.CurrentPaths.Joint.Forest
open Finset Real
noncomputable section
def idx (w : Word) := w.foldl (fun n b => 2*n + b.toNat) 0

theorem idx_append (w : Word) (i : Bool) : idx (w ++ [i]) = 2*idx w + i.toNat := by
  simp [idx]

theorem below (w : Word) : idx w < 2^w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [idx]
  | append_singleton w i h =>
    rw [idx_append,List.length_append,List.length_singleton,pow_succ]
    cases i <;> simp <;> omega

theorem interval (d : ℕ) (w : Word) (i : (uniform d w).Ω) :
    idx w * 2^d ≤ idx ((uniform d w).read i) ∧
    idx ((uniform d w).read i) < (idx w + 1) * 2^d := by
  induction d generalizing w with
  | zero => simp [uniform,Law.pt]
  | succ d ih =>
    have sub (b : Bool) (u : (uniform d (w ++ [b])).Ω) :
        idx w * 2^(d+1) ≤ idx ((uniform d (w ++ [b])).read u) ∧
        idx ((uniform d (w ++ [b])).read u) < (idx w+1)*2^(d+1) := by
      obtain ⟨h,k⟩ := ih _ u
      rw [idx_append] at h k
      rw [pow_succ]
      cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at h k <;> constructor <;> linarith
    revert i
    rw [uniform]
    rintro (i|i|i)
    · exact sub false i
    · exact sub true i
    · exact sub false i

theorem atom_bound (d : ℕ) (w : Word) (x : ℕ) :
    (uniform d w).E (fun u => if idx u = x then 1 else 0) ≤ 1/(2:ℝ)^d := by
  induction d generalizing w with
  | zero => rw [uniform,Law.ptE]; split <;> norm_num
  | succ d ih =>
    rw [uniform,fairE,pow_succ,← div_div]
    have z (v : Word) (h : x < idx v*2^d ∨ (idx v+1)*2^d ≤ x) :
        (uniform d v).E (fun u => if idx u = x then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro i _
      have q := interval d v i
      dsimp only
      rw [if_neg (by omega : idx ((uniform d v).read i) ≠ x),mul_zero]
    by_cases e : x < (idx w*2+1)*2^d
    · rw [z (w ++ [true]) (Or.inl (by simpa [idx_append,mul_comm] using e))]
      linarith [ih (w ++ [false])]
    · rw [z (w ++ [false]) (Or.inr (by simpa [idx_append,mul_comm] using le_of_not_gt e))]
      linarith [ih (w ++ [true])]

def index (d : ℕ) (w : Word) : Fin (2^d) :=
  ⟨idx w % 2^d,Nat.mod_lt _ (by positivity)⟩
theorem index_uniform (d : ℕ) (i : Fin (2^d)) :
    (uniform d []).E (fun w => if index d w = i then 1 else 0) ≤
      1 / ((2^d:ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (atom_bound d [] i.val)
  apply Law.mono
  intro j
  have lt : idx ((uniform d []).read j) < 2^d := by
    simpa only [show idx [] = 0 by rfl,zero_add,one_mul] using (interval d [] j).2
  simp only [Fin.ext_iff,index,Nat.mod_eq_of_lt lt]
  exact le_rfl

end
end FlowShop.CurrentPaths.Joint.Forest

