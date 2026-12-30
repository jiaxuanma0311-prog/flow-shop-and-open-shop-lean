import T2.Comparisons
import T2.OrderCore
import T2.UniformTransfer
namespace FinalT2.Comparisons
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold UniformWork.Quoting
set_option maxHeartbeats 700000
variable {m n : ℕ} {a : Quote.Dense} {s t : Quote.Plan} {U V : ℝ}

theorem ranks (shape : Quote.Shape m n a) (valid : Restricted (Quote.read a) m n)
    (run : RealTimes.Rectangular (Quote.read a) (s a) m n U) :
    Order.StrictRows m n (position s a) ∧
    Order.Respects m n (Quote.read a) (position s a) (s a) := by
  have pair (i j k : ℕ) (hi : i < m) (hj : j < n) (hk : k < n) (ne : j ≠ k) :
      (s a i j + Quote.read a i j ≤ s a i k ∧ position s a i j < position s a i k) ∨
      (s a i k + Quote.read a i k ≤ s a i j ∧ position s a i k < position s a i j) := by
    have p : 0 < Quote.read a i j := ((valid i hi).2 j hj).1
    have q : 0 < Quote.read a i k := ((valid i hi).2 k hk).1
    have pre : s a i j + Quote.read a i j ≤ s a i k ∨
        s a i k + Quote.read a i k ≤ s a i j := by
      rcases lt_or_gt_of_ne ne with h|h
      · exact run.mutex _ _ _ hi h hk p q
      · exact (run.mutex _ _ _ hi h hj q p).symm
    rcases pre with h|h
    · exact Or.inl ⟨h,strict shape (by omega) hj
        ((lt_add_of_pos_right _ (Nat.cast_pos.mpr p)).trans_le h)⟩
    · exact Or.inr ⟨h,strict shape (by omega) hk
        ((lt_add_of_pos_right _ (Nat.cast_pos.mpr q)).trans_le h)⟩
  constructor
  · intro i j k hi hj hk h
    by_contra ne
    rcases pair i j k hi hj hk ne with u|u
    · exact u.2.ne h
    · exact u.2.ne h.symm
  · intro i j k hi hj hk h
    have ne : j ≠ k := by rintro rfl; exact lt_irrefl _ h
    exact ((pair i j k hi hj hk ne).resolve_right (fun z => (not_le.mpr h) z.2.le)).1

theorem finish {p : Grid} {x : ℕ → ℕ → ℝ} (hm : 0 < m) (hn : 0 < n)
    (run : RealTimes.Rectangular p x m n U) :
    ∃ C, Finishes p x m n C := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let f (z : Fin m × Fin n) := x z.1 z.2 + (p z.1 z.2 : ℝ)
  obtain ⟨z,_,maximal⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨f z,⟨run.nonneg,fun i j hi hj =>
    maximal (⟨i,hi⟩,⟨j,hj⟩) (Finset.mem_univ _),run.route,run.mutex⟩,
    z.1,z.2,z.1.isLt,z.2.isLt,rfl⟩

def Dominates (t s : Quote.Plan) : Prop :=
  ∀ a m n, Quote.Shape m n a → 2 ≤ n → n ≤ m → Restricted (Quote.read a) m n →
     (∃ C, RealTimes.Rectangular (Quote.read a) (s a) m n C) ∧
     ∀ i j, i < m → j < n → t a i j ≤ s a i j

theorem transfer {b : ℕ} {c : ℝ} (h : Dominates t s)
    (ht : FinalT2.Uniform.Detailed t c b) : FinalT2.Uniform.Detailed s c b := by
  intro B
  obtain ⟨P,m,n,r,hP,hn,hm,small,height,lo,hi,C,T,out,tp,opt,w⟩ := ht B
  have restrict : Restricted r.matrix m n :=
    fun i hi => ⟨(r.restricted i hi).1,fun j _ => (r.restricted i hi).2 j⟩
  have eq := Quote.cells m n r.matrix
  obtain ⟨⟨C',run⟩,le⟩ := h _ m n (Quote.pack_shape m n r.matrix) r.hn hm
    (eq.symm.restricted restrict)
  obtain ⟨v,ok⟩ := finish (by have := r.hn;omega) (by have := r.hn;omega) (eq.feasible run)
  obtain ⟨i,j,i₀,j₀,top⟩ := out.2
  have l : C ≤ v := top.symm.le.trans
    ((add_le_add (le _ _ i₀ j₀) (le_refl _)).trans (ok.1.cap i j i₀ j₀))
  exact ⟨P,m,n,r,hP,hn,hm,small,height,lo,hi,v,T,ok,tp,opt,fun scale =>
    ⟨(w scale).1,(w scale).2.trans_le (div_le_div_of_nonneg_right l (Nat.cast_nonneg _))⟩⟩

#print axioms ranks
#print axioms transfer
end FinalT2.Comparisons
