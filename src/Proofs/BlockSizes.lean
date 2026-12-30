import BlockApply

/-! Nonzero rows can be charged directly to disjoint job-machine
    incidences. This also removes rows introduced only to give the
    matrix a rectangular index type. -/
namespace FlowShop.Multiscale
open Finset
noncomputable section

namespace Paths
variable {J X : Type} [Fintype J] [Fintype X] (p : Paths J X)

theorem total_columns (ok : p.Valid) :
    ∑ j ∈ range p.H, Fintype.card (p.Col (j+1)) ≤ Fintype.card J * (2*2^p.H) := by
  simp only [Col, Fintype.card_sigma, Fintype.card_fin]
  rw [sum_comm]
  have a := sum_le_sum (s:=univ) (fun j _ => (column_bound (ok.load j)).le)
  simpa only [sum_const,card_univ,smul_eq_mul] using a

abbrev Row (L : ℕ) := Fin L × X × p.Label

def used (L : ℕ) (s : p.Op → ℕ) : Finset (p.Row L) := by
  classical
  exact univ.filter (fun r => ∃ u, p.matrix L (p.rows L s) 0 r u ≠ 0)

theorem witness {L : ℕ} {s : p.Op → ℕ} {r : p.Row L} (h : r ∈ p.used L s) :
    ∃ o : p.Op, p.c o.1 r.2.1 o.2.val ≠ 0 ∧ p.expn o = r.1.val ∧
      p.rows L s r.2.1 o = r.2.2 := by
  classical
  obtain ⟨⟨j,b⟩,nz⟩ := (mem_filter.mp h).2
  by_contra wrong
  apply nz
  unfold matrix entry
  dsimp only
  apply sum_eq_zero
  intro i hi
  have il := mem_range.mp hi
  unfold term
  split
  · rename_i active
    have e : p.c j r.2.1 i = 0 := by
      by_contra ne
      refine wrong ⟨⟨j,⟨i,il⟩⟩,ne,active.2.1,?_⟩
      simpa only [extend,dif_pos il] using active.2.2
    rw [e,zero_mul]
  · rfl

theorem row_budget (ok : p.Valid) (L : ℕ) (s : p.Op → ℕ) :
    (p.used L s).card ≤ Fintype.card J * Fintype.card X := by
  classical
  let pick := fun r : ↥(p.used L s) => (p.witness r.property).choose
  let f := fun r : ↥(p.used L s) => ((pick r).1,r.val.2.1)
  have inj : Function.Injective f := by
    rintro ⟨⟨k,x,a⟩,hr⟩ ⟨⟨l,y,b⟩,hs⟩ h
    let i : ↥(p.used L s) := ⟨(k,x,a),hr⟩
    let j : ↥(p.used L s) := ⟨(l,y,b),hs⟩
    have hi : p.c (pick i).1 x (pick i).2.val ≠ 0 ∧ p.expn (pick i) = k.val ∧
        p.rows L s x (pick i) = a := (p.witness hr).choose_spec
    have hj : p.c (pick j).1 y (pick j).2.val ≠ 0 ∧ p.expn (pick j) = l.val ∧
        p.rows L s y (pick j) = b := (p.witness hs).choose_spec
    have ex : x = y := congrArg Prod.snd h
    have eo : (pick i).1 = (pick j).1 := congrArg Prod.fst h
    have equal : pick i = pick j := by
      generalize pick i = u, pick j = v at hi hj eo ⊢
      obtain ⟨q,m⟩ := u
      obtain ⟨r,n⟩ := v
      change q = r at eo
      subst r
      rw [← ex] at hj
      have eq := ok.sep q x _ m.isLt _ n.isLt hi.1 hj.1
      rw [Fin.ext eq]
    have ek : k = l := Fin.ext (hi.2.1.symm.trans ((congrArg p.expn equal).trans hj.2.1))
    have ea : a = b := by rw [← hi.2.2,← hj.2.2,equal,ex]
    exact Subtype.ext (Prod.ext ek (Prod.ext ex ea))
  simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_le_of_injective f inj

end Paths

namespace Paths
variable {J X : Type} [Fintype J] [Fintype X] (p : Paths J X)

/-- The signing theorem can be invoked solely on nonzero rows. -/
theorem sparse (ok : p.Valid) (li : Signing) (L : ℕ) (s : p.Op → ℕ) :
    ∃ z, p.OneRound L s z := by
  classical
  let M := p.matrix L (p.rows L s) 0
  let A := p.used L s
  let N := fun (r : ↥A) u => M r.val u
  have h (u) : ∑ r, (N r u)^2 ≤ 1 := by
    rw [← sum_subtype A (fun _ => Iff.rfl) (fun r => (M r u)^2)]
    apply le_trans _ (p.matrix_norm ok L (p.rows L s) 0 u)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  obtain ⟨z,hz⟩ := li _ _ N h
  refine ⟨z,p.one_round s z ?_⟩
  intro r
  by_cases hr : r ∈ A
  · exact hz ⟨r,hr⟩
  · have zero (u : p.Col L) : p.matrix L (p.rows L s) 0 r u = 0 := by
      by_contra ne
      exact hr (mem_filter.mpr ⟨mem_univ _,u,ne⟩)
    simp [zero]

end Paths

end
end FlowShop.Multiscale
