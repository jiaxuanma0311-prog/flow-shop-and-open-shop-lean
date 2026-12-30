import T2.Gaps
namespace FinalT2.Uniform
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open UniformWork Wiring.Threshold Closing UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4100
variable {A : Algorithm} {b den : ℕ}

def OnGenerated (A : Algorithm) (L p den b : ℕ) : Prop :=
  ∀ {m n P : ℕ} (r : Routes m n P), L ≤ P → 4^P ≤ n → m ≤ 2^(b*P) →
  RealTimes.Rectangular r.matrix (A.start m n r.matrix) m n (A.time m n r.matrix) ∧
  ∀ y T, RealTimes.Rectangular r.matrix y m n T →
    (den:ℝ)*A.time m n r.matrix ≤ ((p*(Scale.eval m n r.matrix .machines+1):ℕ):ℝ)*T

def rate (b den : ℕ) := Real.log 2 / (((b:ℝ)+2)*den)

theorem rate_pos (b : ℕ) (h : 0 < den) : 0 < rate b den :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

def CorrectPlan (A : Algorithm) (start : Quote.Plan) :=
  ∀ m n p, 2 ≤ n → n ≤ m → Restricted p m n →
    Finishes p (start (Quote.pack m n p)) m n (A.time m n p) ∧
    RealTimes.Rectangular p (A.start m n p) m n (A.time m n p)

theorem detailed {start : Quote.Plan} (hd : 0 < den)
    (plan : CorrectPlan A start) (fail : ∀ L, ¬ OnGenerated A L 1 den b) :
    Detailed start (rate b den) b := by
  intro B
  obtain ⟨L,hL⟩ := exists_nat_gt (2*B)
  by_contra none
  apply fail L
  intro m n P r large jobs small
  have hn := r.hn
  have hm := r.n_le
  obtain ⟨ok,run⟩ := plan _ _ r.matrix hn hm
    (fun i hi => ⟨(r.restricted i hi).1, fun j _ => (r.restricted i hi).2 j⟩)
  refine ⟨run,?_⟩
  obtain ⟨T,opt⟩ := attained (by omega) (by omega) run
  obtain ⟨s,yes⟩ := opt.1
  have ht : 0 < (T:ℝ) := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (yes.nonneg 0 0 (by omega) (by omega))
      (Nat.cast_pos.mpr ((r.restricted 0 (by omega)).2 0).1)) (yes.cap 0 0 (by omega) (by omega))
  have large' : B < (P:ℝ)/2 := by linarith [(Nat.cast_le (α:=ℝ)).mpr large]
  have enough : (den:ℝ)*A.time m n r.matrix ≤ (P:ℝ)*T := by
    by_contra! bad
    apply none
    refine ⟨P,m,n,r,by linarith [Nat.cast_nonneg (α:=ℝ) P],jobs,hm,small,r.height_eq,
      r.variation_bounds.1,r.variation_bounds.2,_,T,ok,Nat.cast_pos.mp ht,opt,fun j => ?_⟩
    obtain ⟨lo,hi⟩ := scales r small j
    refine ⟨large'.trans_le lo,(lt_div_iff₀ ht).mpr ?_⟩
    have l : (den:ℝ)*(rate b den * score (shop r) j) ≤ P := by
      rw [rate,show (den:ℝ)*(Real.log 2 / (((b:ℝ)+2)*den)*score (shop r) j) =
        score (shop r) j * Real.log 2 / ((b:ℝ)+2) by field_simp; ring]
      exact (div_le_iff₀ (by positivity)).mpr (hi.trans_eq (mul_comm _ _))
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) den)
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right l ht.le).trans_lt bad
  intro y t feas
  have am := (r.common_scale small _ (Scale.mem .machines m n _)).1
  exact enough.trans (mul_le_mul (Nat.cast_le.mpr (by omega)) (opt.2 _ _ feas) ht.le
    (Nat.cast_nonneg _))

theorem simultaneous {start : Quote.Plan} (hd : 0 < den)
    (plan : CorrectPlan A start) (fail : ∀ L, ¬ OnGenerated A L 1 den b) :
    HardTogether start (rate b den) :=
  (detailed hd plan fail).together
#print axioms detailed
#print axioms simultaneous
end
end FinalT2.Uniform
