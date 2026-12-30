import T2.Compare

namespace FinalT2
open FlowShop.Compression
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold Closing UniformWork.Quoting
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option exponentiation.threshold 6000

variable {D NP : Class} {M : Native D} {b d P m n : ℕ}

def factor (b d : ℕ) : ℝ :=
  Real.log 2 / (((b:ℝ)+2) * (2*262144) * 5 * (cutDenominator d : ℝ))

theorem factor_pos (b : ℕ) (hd : 0 < d) : 0 < factor b d := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold factor cutDenominator
  positivity

/-- For every route matrix the logarithm of the number of machines, the
number of processing times and the logarithmic variation are all large. -/
def shop (r : Routes m n P) : Shop :=
  ⟨m,n,lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2) r.hn) r.n_le,r.matrix⟩

theorem scales (r : Routes m n P) (h : m ≤ 2^(b*P)) (j : Scale) :
    (P:ℝ)/2 ≤ sizeAt (shop r) j ∧
    score (shop r) j * Real.log 2 ≤ ((b:ℝ)+2)*P := by
  obtain ⟨lo,hi⟩ := r.common_scale h _ (j.mem m n _)
  obtain ⟨l,u⟩ := sandwich j m n r.matrix (shop r).pos
  obtain ⟨a,c⟩ := conversion (shop r) j
  exact ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr lo) (by norm_num)).trans (l.trans c),
    a.trans (u.trans (by exact_mod_cast hi))⟩

theorem threshold_factor {V T : ℕ} {x : ℝ} (hd : 0 < d) (large : 262144 ≤ P)
    (sc : x * Real.log 2 ≤ ((b:ℝ)+2)*P)
    (cap : T ≤ 5*P^2*V) :
    (cutDenominator d : ℝ) * (factor b d * x * T) ≤ cutNumerator 1 P V := by
  have w : P ≤ 2*262144*windows P := by unfold windows; omega
  have w' : (P:ℝ) ≤ 2*262144*(windows P:ℝ) := by exact_mod_cast w
  have h : (0:ℝ) < cutDenominator d := by unfold cutDenominator; positivity
  have y : (T:ℝ) ≤ 5*(P:ℝ)^2*V := by exact_mod_cast cap
  calc
    _ = (x * Real.log 2) / ((b:ℝ)+2) / (2*262144) * (T/5 : ℝ) := by
      unfold factor
      field_simp
      ring
    _ ≤ (P:ℝ) / (2*262144) * (T/5 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [div_le_iff₀ (by positivity),mul_comm (P:ℝ)]
      exact sc
    _ ≤ (windows P:ℝ) * ((P:ℝ)^2*V) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · rw [div_le_iff₀ (by norm_num)]
        linarith only [w']
      · rw [div_le_iff₀ (by norm_num)]
        linarith only [y]
    _ = _ := by unfold cutNumerator; push_cast; ring

/-- The reduction computes one matrix. A failed local consistency test
is a certificate that the input is unsatisfiable. -/
def Gap (b d N : ℕ) (xs : List Clause) (w : W) :=
  (w = W.nil ∧ ¬SAT xs) ∨
  ∃ (P m n : ℕ) (r : Routes m n P),
    N ≤ P ∧ 4^P ≤ n ∧ m ≤ 2^(b*P) ∧
    w = packet P m n r.matrix ∧
    (SAT xs → ∃ y T, RealTimes.Rectangular r.matrix y m n (T:ℕ) ∧
        T ≤ 5*P^2*volume m n P) ∧
    (¬SAT xs → ∀ y C, RealTimes.Rectangular r.matrix y m n C →
      (cutNumerator 1 P (volume m n P) : ℝ) < (cutDenominator d : ℝ)*C)

def Reduction (M : Native D) (b d : ℕ) :=
  ∀ N, ∃ f, M.poly f ∧ ∀ xs, Gap b d N xs (f (formula xs))

def HardTogether (start : Quote.Plan) (c : ℝ) :=
  ∀ B : ℝ, ∃ (P m n : ℕ) (r : Routes m n P), 4^P ≤ n ∧
    ∃ (C : ℝ) (T : ℕ),
    Finishes r.matrix (start (Quote.pack m n r.matrix)) m n C ∧
    0 < T ∧ Opt m n r.matrix T ∧
    ∀ j, B < sizeAt (shop r) j ∧ c * score (shop r) j < C / T

namespace Uniform
variable {b : ℕ}
def Detailed (start : Quote.Plan) (c : ℝ) (b : ℕ) : Prop :=
  ∀ B : ℝ, ∃ (P m n : ℕ) (R : Routes m n P),
    B < (P:ℝ) ∧ 4^P ≤ n ∧ n ≤ m ∧ m ≤ 2^(b*P) ∧
    height R.matrix m n = P+1 ∧ 4^P ≤ SharpFlow.variation R.matrix m n ∧
    SharpFlow.variation R.matrix m n ≤ m ∧
    ∃ (C : ℝ) (T : ℕ), Finishes R.matrix (start (Quote.pack m n R.matrix)) m n C ∧
      0 < T ∧ Opt m n R.matrix T ∧
      ∀ j, B < sizeAt (shop R) j ∧ c * score (shop R) j < C / T

theorem Detailed.together {start : Quote.Plan} {c : ℝ} (q : Detailed start c b) :
    HardTogether start c := by
  intro B
  obtain ⟨P,m,n,r,_,hn,_,_,_,_,_,t⟩ := q B
  exact ⟨P,m,n,r,hn,t⟩

end Uniform

theorem separate {start : Quote.Plan} {c : ℝ} (h : HardTogether start c) (j : Scale) :
    HardAt start j c := by
  intro B
  obtain ⟨P,m,n,r,_,C,T,ok,pos,opt,w⟩ := h B
  exact ⟨shop r,r.hn,r.n_le,fun i hi => ⟨(r.restricted i hi).1,
    fun k _ => (r.restricted i hi).2 k⟩,(w j).1,C,T,ok,pos,opt,(w j).2⟩

def decideSAT (f g : W → W) (d : ℕ) (s : W) : W :=
  let a := f s
  if a = .nil then W.bit false else compareTime g d a

theorem decide_poly (ops : CheckOps M) {f g : W → W} (hf : M.poly f) (hg : M.poly g) (d : ℕ) :
    M.poly (decideSAT f g d) := by
  have h := M.branch (M.eq hf (M.const .nil)) (M.const (.bit false))
    (M.compose hf (compare_poly ops hg d))
  simpa only [decideSAT,W.ok,decide_eq_true_eq] using h

/-- A rejected satisfiable formula supplies a single simultaneous witness. -/
theorem rejected {f g : W → W} {start : Quote.Plan} {xs : List Clause} {N : ℕ} {B : ℝ}
    (alg : RealizesPlan g start) (hd : 0 < d) (big : 262144 ≤ N) (hb : B < (N:ℝ)/2)
    (gap : Gap b d N xs (f (formula xs))) (sat : SAT xs)
    (fail : ¬ (decideSAT f g d (formula xs)).ok = true) :
    ∃ (P m n : ℕ) (r : Routes m n P),
    B < (P:ℝ) ∧ 4^P ≤ n ∧ n ≤ m ∧ m ≤ 2^(b*P) ∧
    height r.matrix m n = P+1 ∧ 4^P ≤ SharpFlow.variation r.matrix m n ∧
    SharpFlow.variation r.matrix m n ≤ m ∧
    ∃ (C : ℝ) (T : ℕ),
    Finishes r.matrix (start (Quote.pack m n r.matrix)) m n C ∧
    0 < T ∧ Opt m n r.matrix T ∧
    ∀ j, B < sizeAt (shop r) j ∧ factor b d * score (shop r) j < C / T := by
  rcases gap with h | ⟨P,m,n,r,hN,hn,hm,eq,yes,_⟩
  · exact (h.2 sat).elim
  obtain ⟨C,run,iff⟩ := compare_correct alg d r
  have miss : (cutNumerator 1 P (volume m n P) : ℝ) < (cutDenominator d : ℝ)*C := by
    apply lt_of_not_ge
    intro h
    apply fail
    simp only [decideSAT,eq,packet,reduceCtorEq,↓reduceIte]
    exact iff.mpr h
  obtain ⟨y,T₀,feas,up⟩ := yes sat
  have jm := r.hn
  have im := r.n_le
  obtain ⟨T,opt⟩ := attained (by omega) (by omega) feas
  have le : T ≤ T₀ := by exact_mod_cast opt.2 _ _ feas
  obtain ⟨s,ok⟩ := opt.1
  have ht : 0 < (T:ℝ) := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (ok.nonneg 0 0 (by omega) (by omega))
      (Nat.cast_pos.mpr ((r.restricted 0 (by omega)).2 0).1)) (ok.cap 0 0 (by omega) (by omega))
  have large : B < (P:ℝ) := by
    linarith only [hb,(Nat.cast_le (α:=ℝ)).mpr hN,Nat.cast_nonneg (α:=ℝ) P]
  refine ⟨P,m,n,r,large,hn,r.n_le,hm,r.height_eq,r.variation_bounds.1,
    r.variation_bounds.2,C,T,run,Nat.cast_pos.mp ht,opt,fun j => ?_⟩
  have sc := scales r hm j
  refine ⟨hb.trans_le ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hN)
    (by norm_num : (0:ℝ) ≤ 2)).trans sc.1),(lt_div_iff₀ ht).mpr ?_⟩
  exact lt_of_mul_lt_mul_left ((threshold_factor hd (big.trans hN) sc.2 (le.trans up)).trans_lt miss)
    (Nat.cast_nonneg _)

theorem accepted {f g : W → W} {start : Quote.Plan} {xs : List Clause} {N : ℕ}
    (alg : RealizesPlan g start) (gap : Gap b d N xs (f (formula xs)))
    (ok : (decideSAT f g d (formula xs)).ok = true) : SAT xs := by
  rcases gap with ⟨eq,_⟩ | ⟨P,m,n,r,_,_,_,eq,_,no⟩
  · simp [decideSAT,eq,W.ok] at ok
  obtain ⟨C,run,iff⟩ := compare_correct alg d r
  by_contra hn
  apply not_le_of_gt (no hn _ C run.1)
  apply iff.mp
  simp only [decideSAT,eq,packet,reduceCtorEq,↓reduceIte] at ok
  exact ok

theorem simultaneous_failure (ops : CheckOps M) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (hd : 0 < d) (red : Reduction M b d)
    {start : Quote.Plan} (algorithm : ExplicitProgram M start) :
    Uniform.Detailed start (factor b d) b := by
  obtain ⟨g,hg,alg⟩ := algorithm
  change RealizesPlan g start at alg
  intro B
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2*B) 262144)
  have hb : B < (N:ℝ)/2 := by linarith [(max_lt_iff.mp hN).1]
  have big : 262144 ≤ N := by exact_mod_cast (max_lt_iff.mp hN).2.le
  obtain ⟨f,hf,hgap⟩ := red N
  by_contra bad
  apply sep
  apply Set.Subset.antisymm incl
  intro L hl
  obtain ⟨u,hu,trans⟩ := source L hl
  apply M.accepts (M.compose hu (decide_poly ops hf hg d))
  intro x
  obtain ⟨xs,eq,iff⟩ := trans x
  rw [eq,iff]
  refine ⟨accepted alg (hgap xs),?_⟩
  intro sat
  by_contra fail
  exact bad (rejected alg hd big hb (hgap xs) sat fail)

theorem from_reduction (ops : CheckOps M) (source : ThreeSAT M.standard NP)
    (incl : D ⊆ NP) (sep : D ≠ NP) (hd : 0 < d) (red : Reduction M b d) : Explicit M := by
  refine ⟨factor b d,factor_pos b hd,fun start alg => ?_⟩
  have h := simultaneous_failure ops source incl sep hd red alg
  exact ⟨separate h.together _,separate h.together _,separate h.together _⟩

#print axioms from_reduction
#print axioms simultaneous_failure
end
end FinalT2
