import PaperLink.Scales
namespace PaperLink.Flow

open SharpFlow FlowShop SharpFlow.Advice.Eliminate
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold Closing
open SharpFlow.Tests.Ports.Numbered UniformWork.Quoting
open FinalT2

noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

/-- `bad` refers to the actual makespan of the proposed schedule, attained
at one of the visits, and to the same optimum as the upper bound. -/
def bad (start : Quote.Plan) (c : ℝ) (B : ℝ) :=
  ∃ (P m n : ℕ) (r : Routes m n P) (C : ℝ) (T : ℕ),
    2 ≤ n ∧ n ≤ m ∧ B < m ∧
    (∀ i, i < m → (∃! k, k < n ∧ 1 < r.matrix i k) ∧
      ∀ k, k < n → 1 ≤ r.matrix i k ∧ r.matrix i k ≤ (m^2+1)*m+1) ∧
    (let x := listStart (m:=m) (n:=n) (start (Quote.pack m n r.matrix))
     (asInput r).Feasible x C ∧ ∃ a, x a + (asInput r).p a = C) ∧
    0 < T ∧ IsLeast {t | Upper.meets (asInput r) t} (T:ℝ) ∧
    B < ((asInput r).h:ℝ) ∧ B < Real.log (((asInput r).r:ℝ)+2) / Real.log 2 ∧
    ∀ j, c * approximation (asInput r) j * T < C

theorem bad_of_simultaneous {start : Quote.Plan} {c : ℝ}
    (h : HardTogether start c) (B : ℝ) : bad start c B := by
  obtain ⟨P,m,n,r,_,C,T,out,pos,opt,hs⟩ := h B
  refine ⟨P,m,n,r,C,T,r.hn,r.n_le,(hs .machines).1,fun i hi => ⟨(r.restricted i hi).1,
    fun k _ => (r.restricted i hi).2 k⟩,?_,pos,(same_optimum r T).mp opt,?_,?_,?_⟩
  · refine ⟨(rectangular_iff_input_feasible r.matrix (r.hn.trans r.n_le)
      (le_trans (by decide : 1 ≤ 2) r.hn) _ C).mp out.1,?_⟩
    obtain ⟨i,j,hi,hj,eq⟩ := out.2
    refine ⟨cell ⟨i,hi⟩ ⟨j,hj⟩,?_⟩
    simp only [asInput,listStart_cell,input_p_cell]
    exact eq
  · change B < approximation (asInput r) .lengths
    rw [same_scale]
    exact (hs .lengths).1
  · change B < approximation (asInput r) .variation
    rw [same_scale]
    exact (hs .variation).1
  · intro j
    rw [same_scale]
    exact (lt_div_iff₀ (Nat.cast_pos.mpr pos)).mp (hs j).2

/-- The two algorithmic bounds and the three lower bounds compared on
one common input. This is a bridge, with the reduction still an argument. -/
theorem joint_of_reduction {D NP : Class} {M : Native D} {b d : ℕ}
    (ops : CheckOps M) (source : ThreeSAT M.standard NP) (incl : D ⊆ NP)
    (sep : D ≠ NP) (hd : 0 < d) (red : Reduction M b d) (li : FinalT1.Li) :
    (∀ s, Upper.guarantee s li false (6928902 * approximation s .machines) ∧
      Upper.guarantee s li true (13857804 * min (approximation s .lengths)
        (approximation s .variation))) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ start, ExplicitProgram M start → ∀ B, bad start c B := by
  refine ⟨fun s => ⟨Upper.theorem1 s li,Upper.corollary1 s li⟩,
    factor b d,factor_pos b hd,?_⟩
  intro start alg
  exact bad_of_simultaneous (simultaneous_failure ops source incl sep hd red alg).together

#print axioms joint_of_reduction
end
end PaperLink.Flow
