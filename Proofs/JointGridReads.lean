import JointDyadic
import JointGridIndex
namespace FlowShop.CurrentPaths.Joint.Orders
open Forest Endpoints Table Finset Records
noncomputable section
variable {T D : ℕ} (a : Sample (Fin (2^D)) T) (lab : a.label = index D) (dep : a.d = D)
include lab dep
theorem balance (t : Clock T) :
    Balanced D (fun u => (2:ℝ)^D * a.F (index D u,t) - output a u t) D [] := by
  intro i
  have h := output_joint a i t
  rw [dep,lab] at h
  have e : (fun u => if index D u = i then (2:ℝ)^D*a.F (index D u,t)-output a u t else 0) =
      (fun u => ((2:ℝ)^D*a.F (i,t))*(if index D u = i then 1 else 0) -
        (if index D u = i then output a u t else 0)) := by
    funext u
    by_cases eq : index D u = i <;> simp [eq]
  rw [e,Law.minus,Law.scale,h,exact_index,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem local_mass (w : Word) (d : ℕ) (hw : w.length+d = D)
    (h : Bin T) (i : Clock T) :
    grid (index D) d w (block univ h i) a.F =
      (2:ℝ)^d / (2:ℝ)^D * groupedLaw a d w h i := by
  have point (t : Clock T) : (2:ℝ)^D * (uniform d w).E (fun u => a.F (index D u,t)) =
      (uniform d w).E (fun u => output a u t) := by
    have q := at_prefix _ (balance a lab dep t) w d hw
    rw [Law.minus,Law.scale] at q
    exact sub_eq_zero.mp q
  have eq : groupedLaw a d w h i =
      (2:ℝ)^D*(uniform d w).E (fun x => ∑ t ∈ block univ h i, a.F (index D x,t)) := by
    unfold groupedLaw
    simp only [← Law.interchange,Law.scale,← point]
    rw [block,sum_filter,mul_sum]
    exact sum_congr rfl (fun t _ => by by_cases e : h t = i <;> simp [ind,e])
  rw [eq,grid]
  field_simp
  ring

theorem local_fee (w : Word) (d : ℕ) (hw : w.length+(d+1) = D) (h : Bin T) :
    one (index D) d w h univ a.F = (2:ℝ)^(d+1)/2^D * info a d w h := by
  unfold one info
  have e (b : Bool) : (w++[b]).length+d = D := by simp; omega
  simp only [local_mass a lab dep _ _ (e false),local_mass a lab dep _ _ (e true),fork_scale,←mul_sum]
  rw [pow_succ]
  ring

theorem fork_sum (H : Policy T) (F : Bins T)
    (eq : ∀ v, F v = H (remaining a.j v)) (w v : Word) (d j : ℕ)
    (hw : w.length+d = D) (hj : remaining a.j v = j) :
    cost (index D) H d j w univ a.F = (2:ℝ)^d/2^D * forks a F d j w v := by
  induction d generalizing w v j with
  | zero => simp [cost,forks]
  | succ d ih =>
    cases j with
    | zero => simp [cost,forks]
    | succ j =>
      have f : remaining a.j (false::v) = j := by simp [remaining] at hj ⊢;omega
      have g : remaining a.j (true::v) = j+1 := by simpa [remaining] using hj
      rw [cost,forks,ih _ _ _ (by simp;omega) f,ih _ _ _ (by simp;omega) g,
        local_fee a lab dep w d hw,eq,hj,pow_succ]
      ring

theorem exact_charge (H : Policy T) (F : Bins T) (eq : ∀ v, F v = H (remaining a.j v)) :
    sumCost (index D) H a.j D a.k [] a.F = readsJ a F := by
  have go (d k : ℕ) (w : Word) (hw : w.length+d = D) :
      sumCost (index D) H a.j d k w a.F =
        (2:ℝ)^d/2^D * startInfo a F a.j d k w := by
    induction d generalizing k w with
    | zero =>
      cases k with
      | zero => rw [sumCost,startInfo];exact fork_sum a lab dep _ _ eq w [] 0 a.j hw (by simp [remaining])
      | succ k => simp [sumCost,startInfo]
    | succ d ih =>
      cases k with
      | zero => rw [sumCost,startInfo];exact fork_sum a lab dep _ _ eq w [] _ _ hw (by simp [remaining])
      | succ k =>
        rw [sumCost,startInfo,ih k _ (by simp;omega),ih (k+1) _ (by simp;omega),pow_succ]
        ring
  rw [go _ _ _ (by simp),readsJ,dep,div_self (by positivity),one_mul]
end
end FlowShop.CurrentPaths.Joint.Orders
