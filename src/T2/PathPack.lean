import T2.PathDigits
import T2.PathCorrection
set_option maxHeartbeats 120000
namespace FinalT2.Path.Replay
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Kernel

theorem same_digits (P : ℕ) (s t : ℕ → ℕ) (h : ∀ j < cols, s j = t j) :
    combine P s = combine P t := by
  have aux (l : List ℕ) (a : ∀ j ∈ l, s j = t j) :
      l.foldr (fun c z => s c + letters P*z) 0 = l.foldr (fun c z => t c + letters P*z) 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.foldr_cons,List.foldr_cons,a x (by simp),ih (fun i z => a i (by simp [z]))]
  exact aux (List.range cols) (fun j v => h j (List.mem_range.mp v))

variable {P k T : ℕ} {hp : 2 ≤ P}

def separate (hp : 2 ≤ P) (port : PortMap) (n : ℕ) (v : Node)
    (s : Initial P × Common P k) : Block :=
  ⟨v,s.1.val,capInput P v.zeros n,fun a =>
    traverse P hp port k a.node
      (follow port (depth P+k*freshBits P) (walk P) s.2.val a.port) a.count⟩

theorem packed_output (hp : 2 ≤ P) (port : PortMap) (n : ℕ) (v : Node) (go : ¬v.stop)
    (M : Matrix P hp) (s : Initial P × Common P k) (r : Picks P) :
    output (separate hp port n v s) (fill (constructed P hp) M r) =
    traverse P hp port (k+1) v (pack P k (s,r)).val n := by
  rcases s with ⟨x,y⟩
  let u := (pack P k ((x,y),r)).val
  let a := separate hp port n v (x,y)
  let b := child P hp port k u n v
  let N := fill (constructed P hp) M r
  let L := selected P hp u
  have eq (i : Index P hp) : combine P (fun j => (N j i.rev).val) =
      combine P (fun j => (L j i.rev).val) := by
    apply same_digits
    intro j hj
    have ind : (⟨u / 2^(25*g P+13*walk P*j) % countRows P,
        Nat.mod_lt _ (by unfold countRows; positivity)⟩ : Fin (countRows P)) = r ⟨j,hj⟩ :=
      Fin.ext (packed_digit x y r ⟨j,hj⟩)
    simp only [N,L,fill,dif_pos hj,selected,ind]
  have children : a.children = b.children := by
    funext i
    simp only [a,b,child,separate,childSeed,u,pack_high,Nat.mod_eq_of_lt y.isLt]
  have start : first (g P) a.v a.seed = first (g P) b.v b.seed := by
    simp only [a,b,child,separate,u,pack_low,first_low]
  have adv : advanceBlock a N = advanceBlock b L := by
    funext H i
    unfold advanceBlock
    simp only [eq,a,b,separate,child]
  rw [←output_actual _ _ _ _ _ _ _ go]
  change output a N = output b L
  simp only [output,children,start,adv];try rfl


noncomputable section
def layer (hp : 2 ≤ P) (k : ℕ) (port : PortMap) (n : ℕ) (v : Node)
    (A : Finset (ℕ × ℕ)) (u t : Clock T) (M : Matrix P hp) :=
  mean fun s : Initial P × Common P k =>
    batch id (pass (separate hp port n v s) A u t) cols M

theorem packed_cdf (hp : 2 ≤ P) (k : ℕ) (port : PortMap) (n : ℕ) (v : Node)
    (go : ¬v.stop) (A : Finset (ℕ × ℕ)) (u t : Clock T) (M : Matrix P hp) :
    (Reference.genClock A P hp port (k+1) v n t).E (bit u.val) =
      mean fun s : Initial P × Common P k =>
        batch (constructed P hp) (pass (separate hp port n v s) A u t) cols M := by
  rw [Reference.genClock,Law.mapE,drawE,mean_equiv (pack P k),mean_product]
  apply congrArg mean
  funext s;rw [batch]
  apply congrArg mean
  funext r
  rw [pass,packed_output hp port n v go]
  rfl

#print axioms packed_cdf

theorem generated_column_tail (hp : 2 ≤ P) (large : 3000 ≤ g P)
    (k : ℕ) (port : PortMap) (n : ℕ) (v : Node)
    (go : ¬v.stop) (A : Finset (ℕ × ℕ)) (u t : Clock T) (M : Matrix P hp) :
    let p := 1-layer hp k port n v A u t M
    let q := 1-(Reference.genClock A P hp port (k+1) v n t).E (bit u.val)
    p - rel P*min p (1-p) - 1/(P:ℝ)^200 ≤ q := by
  let p := layer hp k port n v A u t M
  let q := (Reference.genClock A P hp port (k+1) v n t).E (bit u.val)
  have c : Compares (factor P hp) (Rounding.eps P) cols p q := by
    unfold p q layer
    rw [packed_cdf hp k port n v go A u t M]
    exact Compares.avg fun s => compare_columns (separate hp port n v s) go M A u t large cols
  have p₀ : 0 ≤ p := by
    refine (mean_const (A:=Initial P × Common P k) 0).symm.le.trans (mean_mono ?_)
    intro s
    refine (mean_const (A:=Fin cols → Row P hp) 0).symm.le.trans (mean_mono ?_)
    intro x;unfold pass;split <;> norm_num
  have p₁ : p ≤ 1 := by
    refine (mean_mono ?_).trans (mean_const (A:=Initial P × Common P k) 1).le
    intro s
    refine (mean_mono ?_).trans (mean_const (A:=Fin cols → Row P hp) 1).le
    intro x;unfold pass;split <;> norm_num
  have h := relative_bound c (big_factor hp) (by unfold Rounding.eps; positivity) p₁
  have r := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr (factor_control hp).1)
    (le_min p₀ (sub_nonneg.mpr p₁))
  change 1-p-rel P*min (1-p) (1-(1-p))-1/(P:ℝ)^200 ≤ 1-q
  rw [sub_sub_cancel,min_comm]
  linarith [additive_control hp]

#print axioms generated_column_tail
end
end FinalT2.Path.Replay
