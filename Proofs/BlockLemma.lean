import BlockApply

/-! Lemma 1 for paths with rational coefficients sharing integer
    denominator R.  A batch consists of a nominal exponent k and an
    integer timestamp 2^k times its key. -/
namespace FlowShop.Multiscale
open Finset FlowShop.Windows FlowShop.Batching
noncomputable section

namespace Paths
variable {J X : Type} [Fintype J] [Fintype X] (p : Paths J X)

theorem small (ok : p.Valid) (x : X) (k : ℕ) (o : p.Op) :
    p.classW x k o ≤ p.R := by
  have t := (single_le_sum (f:=fun y => p.c o.1 y o.2.val ^ 2)
    (fun y _ => sq_nonneg _) (mem_univ x)).trans (ok.norm o.1 _ o.2.isLt)
  have a : p.c o.1 x o.2.val ≤ 1 := by nlinarith
  rw [c,div_le_one (Nat.cast_pos.mpr p.pos)] at a
  unfold classW
  split
  · exact_mod_cast a
  · exact Nat.zero_le _

theorem capacity (ok : p.Valid) (x : X) (k : ℕ) :
    2^k * (∑ o, p.classW x k o) ≤ 2^p.H * p.R := by
  rw [mul_sum]
  apply le_trans _ (ok.cap x)
  apply sum_le_sum
  intro o _
  unfold classW
  split
  · rename_i eq
    rw [eq]
  · simp

theorem exp_le (ok : p.Valid) (o : p.Op) : p.expn o ≤ p.H := by
  have h := before (p.e o.1) o.2.isLt
  have a : 2^(p.expn o) ≤ (2:ℕ)^p.H :=
    (Nat.le_add_left _ _).trans (h.trans (ok.load o.1))
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp a

def stamps (s : p.Op → ℕ) (k : ℕ) :=
  (univ.filter (fun o => p.expn o = k)).image (fun o => up (s o) (2^k))

omit [Fintype J] [Fintype X] in
theorem moves (f : Signs (J:=J)) (j : ℕ) (hj : j < p.H) (o : p.Op) :
    p.clk f j o = p.clk f (j+1) o +
      if p.flags f (j+1) (p.group (j+1) o) then 2^j else 0 :=
  shift _ _ hj _

theorem stamp_keys (ok : p.Valid) (f : Signs (J:=J)) (k : ℕ) :
    BatchKeys (2^k) (2^p.H) (p.stamps (p.clk f 0) k).card := by
  refine ⟨(p.stamps (p.clk f 0) k).toList,length_toList _,nodup_toList _,?_⟩
  intro x hx
  obtain ⟨o,h,rfl⟩ := mem_image.mp (mem_toList.mp hx)
  refine ⟨p.clk f 0 o,?_,rfl⟩
  rw [← (mem_filter.mp h).2]
  exact (horizon (ok.load o.1) (f o.1) 0 o.2.isLt).le

theorem few_stamps (ok : p.Valid) (f : Signs (J:=J)) (k : ℕ) :
    (p.stamps (p.clk f 0) k).card * 2^k ≤ 6*2^p.H := by
  by_cases low : k ≤ p.H
  · exact key_count (by positivity) (pow_dvd_pow _ low) (p.stamp_keys ok f k)
  · have e : (univ.filter (fun o : p.Op => p.expn o = k)) = ∅ := by
      ext o
      have ne : p.expn o ≠ k := fun ho => low (ho ▸ p.exp_le ok o)
      simp [ne]
    simp [stamps,e]

structure Certificate (p : Paths J X) (s : p.Op → ℕ) : Prop where
  completes : ∀ o, s o + 2^(p.expn o) ≤ 6 * 2^p.H
  route : ∀ j (i l : Fin (p.n j)), i < l →
    stamp (s ⟨j,i⟩) (2^(p.e j i.val)) < stamp (s ⟨j,l⟩) (2^(p.e j l.val))
  keys : ∀ k, BatchKeys (2^k) (2^p.H) (p.stamps s k).card
  count : ∀ k, (p.stamps s k).card * 2^k ≤ 6*2^p.H
  cost : ∀ x k z, batch (p.classW x k) s (2^k) z ≤ 8*(G+1)*p.R

theorem certificate_of_rounds (ok : p.Valid) (f : Signs (J:=J))
    (good : ∀ L, 0 < L → L ≤ p.H → p.Good f L) :
    p.Certificate (p.clk f 0) := by
  refine ⟨fun o => (horizon (ok.load o.1) (f o.1) 0 o.2.isLt).le,
    fun j _ _ lt => stamp_order (p.e j) (f j) p.H lt,
    p.stamp_keys ok f,p.few_stamps ok f,?_⟩
  intro x k z
  by_cases h : k ≤ p.H
  · exact greedy_batch h (p.classW x k) p.pos (p.small ok x k) (p.clk f)
      (fun j o => p.flags f j (p.group j o)) (p.capacity ok x k) (p.moves f)
      (fun j lt le => good j (by omega) le k lt x) z
  · have zero (o : p.Op) : p.classW x k o = 0 := by
      have ne : p.expn o ≠ k := fun e => h (e ▸ p.exp_le ok o)
      exact if_neg ne
    simp [batch,zero]

theorem lemma_one (ok : p.Valid) (li : Signing) :
    ∃ s, p.Certificate s := by
  obtain ⟨f,g⟩ := p.cascade (fun L _ _ => p.signing ok li L)
  exact ⟨p.clk f 0,p.certificate_of_rounds ok f g⟩

end Paths

end
end FlowShop.Multiscale
