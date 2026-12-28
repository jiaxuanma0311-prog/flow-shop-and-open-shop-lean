import JointWordMarginal
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace Forest Records
noncomputable section
variable {T : ℕ} {Y : Type} (a : Sample Y T) (H : Bins T)

def groupedLaw (d : ℕ) (w : Word) (h : Bin T) (i : Clock T) :=
  (uniform d w).E (fun x => ∑ t, ind h i t * output a x t)
theorem group_pos (d : ℕ) (w : Word) (h : Bin T) (i : Clock T) :
    0 ≤ groupedLaw a d w h i := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg ((uniform d w).nn _)
  apply sum_nonneg
  intro t _
  exact mul_nonneg (by unfold ind;split <;> norm_num) (output_pos a _ _)
theorem group_total (d : ℕ) (w : Word) (h : Bin T) :
    ∑ i, groupedLaw a d w h i = 1 := by
  simp only [groupedLaw,output_group,norm_marked]

def info (d : ℕ) (w : Word) (h : Bin T) :=
  (∑ i, fork (groupedLaw a d (w++[false]) h i) (groupedLaw a d (w++[true]) h i))/2

theorem info_bound (d : ℕ) (w : Word) (h : Bin T) :
    distance (marked (retained a) d (w++[false]) h) (marked (retained a) d (w++[true]) h)
      ≤ 8*info a d w h := by
  have le := sum_le_sum (s:=univ) (fun i _ => fork_low (group_pos a d (w++[false]) h i)
    (group_pos a d (w++[true]) h i))
  rw [← mul_sum] at le
  unfold info distance
  simp only [groupedLaw,output_group] at le ⊢
  exact le.trans_eq (by ring)

def forks : ℕ → ℕ → Word → Word → ℝ
  | 0, _, _, _ => 0
  | _+1, 0, _, _ => 0
  | d+1, j+1, w, v =>
    info a d w (H v) +
      (forks d j (w++[false]) (false::v) + forks d (j+1) (w++[true]) (true::v))/2

theorem forks_bound (d j : ℕ) (w v : Word) :
    actual (retained a) H d j w v ≤ 8*forks a H d j w v := by
  induction d generalizing j w v with
  | zero => simp [actual,forks]
  | succ d ih =>
    cases j with
    | zero => simp [actual,forks]
    | succ j =>
      rw [actual,forks]
      linarith only [info_bound a d w (H v),ih j (w++[false]) (false::v),
        ih (j+1) (w++[true]) (true::v)]

def startInfo (j : ℕ) : ℕ → ℕ → Word → ℝ
  | d, 0, w => forks a H d j w []
  | 0, _+1, _ => 0
  | d+1, k+1, w =>
      (startInfo j d k (w++[false])+startInfo j d (k+1) (w++[true]))/2

theorem start_bound (j d k : ℕ) (w : Word) :
    prior (retained a) H j d k w ≤ 8*startInfo a H j d k w := by
  induction d generalizing k w with
  | zero =>
    cases k with
    | zero => rw [prior,startInfo]; exact forks_bound _ _ _ _ _ _
    | succ k => simp [prior,startInfo]
  | succ d ih =>
    cases k with
    | zero => rw [prior,startInfo]; exact forks_bound _ _ _ _ _ _
    | succ k =>
      rw [prior,startInfo]
      linarith only [ih k (w++[false]),ih (k+1) (w++[true])]

def readsJ := startInfo a H a.j a.d a.k []
theorem reads_info : readsC a H ≤ 8*readsJ a H := start_bound _ _ _ _ _ _
end
end FlowShop.CurrentPaths.Joint.Endpoints
