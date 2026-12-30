import JobShop.BoolGap

/-! Directed agreeing pairs for the equal-tag bound. -/

namespace JS.BoolSys
noncomputable section
open Finset
open scoped Classical
open JS.Assign
variable {V E : Type} {φ : E → Clause V} {p B m g d Δ D : ℕ}
variable [NeZero g]

def select (h : 0 < D) (z : Job m g → ℕ) (j : Job m g) : Fin D :=
  ⟨z j % D, Nat.mod_lt _ h⟩

omit [NeZero g] in
theorem select_eq (h : 0 < D) (z : Job m g → ℕ) (j : Job m g) {a : Fin D}
    (ha : z j = a.val) : select h z j = a := by
  apply Fin.ext
  simp [select, ha, Nat.mod_eq_of_lt a.isLt]

variable (f : Allocation m g d φ) (pos : Position (Copy m) V E p)
    (hB : 0 < B^p) (z : Job m g → ℕ)

def edge : Finset (Job m g × Job m g) :=
  univ.filter fun u => u.1.1 ≠ u.2.1 ∧
    Agree f pos (select hB z) u.1.1 u.2.1 u.1.2 u.2.2

theorem mem_edge (x y : Job m g) (s : Meeting g) (hx : job x.1 s = x.2)
    (hy : job y.1 s = y.2) (hne : x ≠ y)
    {a b : Fin (B^p)} (ha : z x = a.val) (hb : z y = b.val)
    (he : answer f pos s x.1 a = answer f pos s y.1 b) :
    (x,y) ∈ edge f pos hB z := by
  have hxy : x.1 ≠ y.1 := by
    intro h
    exact hne (Prod.ext h (hx.symm.trans (by rwa [h])))
  refine mem_filter.mpr ⟨mem_univ _, hxy, s, hx, hy, ?_⟩
  change answer f pos s x.1 (select hB z x) = answer f pos s y.1 (select hB z y)
  rw [select_eq hB z x ha, select_eq hB z y hb, he]

def pairSlice (i j : Fin m) :=
  (edge f pos hB z).filter fun u => (u.1.1,u.2.1) = (i,j)

theorem slice_sub (i j : Fin m) {u : Job m g × Job m g}
    (hu : u ∈ pairSlice f pos hB z i j) :
    u.1.1 = i ∧ u.2.1 = j ∧ i ≠ j ∧
      Agree f pos (select hB z) i j u.1.2 u.2.2 := by
  obtain ⟨hu',heu⟩ := mem_filter.mp hu
  obtain ⟨hi,hj⟩ := Prod.ext_iff.mp heu
  dsimp only at hi hj
  subst i; subst j
  exact ⟨rfl,rfl,(mem_filter.mp hu').2⟩

theorem count_slice (i j : Fin m) (c : Copy m) (rev : Bool)
    (hc : (lhs c, rhsGroup c) = if rev then (j,i) else (i,j)) :
    ((pairSlice f pos hB z i j).card : ℝ) ≤
      ∑ x, ((neighbours f pos (select hB z) c x).card : ℝ) := by
  let flip := fun u : Job m g × Job m g =>
    if rev then (⟨u.2.2,u.1.2⟩ : Σ _ : ZMod g, ZMod g) else ⟨u.1.2,u.2.2⟩
  rw [← Nat.cast_sum, Nat.cast_le, ← card_sigma]
  apply card_le_card_of_injOn flip
  · intro u hu
    obtain ⟨_,_,_,h⟩ := slice_sub f pos hB z i j hu
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hc
      exact mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    · simp only [↓reduceIte] at hc
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hc
      exact mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,agree_symm _ _ _ h⟩⟩
  · intro u hu v hv he
    obtain ⟨hi,hj,_⟩ := slice_sub f pos hB z i j hu
    obtain ⟨hi',hj',_⟩ := slice_sub f pos hB z i j hv
    cases rev <;> simp [flip] at he
    · exact Prod.ext (Prod.ext (hi.trans hi'.symm) he.1) (Prod.ext (hj.trans hj'.symm) he.2)
    · exact Prod.ext (Prod.ext (hi.trans hi'.symm) he.2) (Prod.ext (hj.trans hj'.symm) he.1)

variable [Fintype E] [Fintype V]

theorem edge_slice (i j : Fin m) {θ γ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 0 < Fintype.card E)
    (hd : 5 * ((27 * (8*deg Δ) : ℕ) : ℝ)^6 * JS.Dense.failure (θ/2) d < γ)
    (hbal : BalancedCopies f Δ) (no : Gap φ γ) :
    ((pairSlice f pos hB z i j).card : ℝ) ≤ θ * g^2 := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (count_slice f pos hB z i j ⟨(i,j),hij⟩ false rfl).trans
      (lemma06 f pos _ _ hθ hθ1 hM hd hbal no).le
  · subst j
    have hem : pairSlice f pos hB z i i = ∅ := by
      ext u
      exact ⟨fun hu => ((slice_sub f pos hB z i i hu).2.2.1 rfl).elim,
        fun hu => by simp at hu⟩
    rw [hem, card_empty, Nat.cast_zero]
    positivity
  · exact (count_slice f pos hB z i j ⟨(j,i),hij⟩ true rfl).trans
      (lemma06 f pos _ _ hθ hθ1 hM hd hbal no).le

theorem edge_bound {η γ : ℝ} (hm : 0 < m) (hθ : 0 < (η/m)^2) (hθ1 : (η/m)^2 ≤ 1)
    (hM : 0 < Fintype.card E)
    (hd : 5 * ((27 * (8*deg Δ) : ℕ) : ℝ)^6 * JS.Dense.failure ((η/m)^2/2) d < γ)
    (hbal : BalancedCopies f Δ) (no : Gap φ γ) :
    ((edge f pos hB z).card : ℝ) ≤ (η * g)^2 := by
  apply JS.allGroups Prod.fst (edge f pos hB z) η g (by simpa using hm)
  intro i j
  rw [Fintype.card_fin]
  exact edge_slice f pos hB z i j hθ hθ1 hM hd hbal no

end
end JS.BoolSys

