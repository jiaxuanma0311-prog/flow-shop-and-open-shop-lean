import WholePool

namespace FlowShop.Whole
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
noncomputable section
open scoped Classical


variable {s : Shop} {i j l : ℕ}
def ix (hi : i < s.m) (hj : j < s.n) (hp : 0 < s.p i j) : Fin ((build s).n ⟨j,hj⟩) :=
  ((keys s j).orderIsoOfFin rfl).symm ⟨owner s j i, (belongs hi hp).1⟩
def address (hi : i < s.m) (hj : j < s.n) (hp : 0 < s.p i j) : Op s :=
  ⟨⟨j,hj⟩,ix hi hj hp⟩

theorem index_key (hi : i < s.m) (hj : j < s.n) (hp : 0 < s.p i j) :
    idx s j (ix hi hj hp).val = owner s j i := by
  rw [idx,dif_pos (show (ix hi hj hp).val < (keys s j).card from (ix hi hj hp).isLt)]
  exact congrArg Subtype.val (((keys s j).orderIsoOfFin rfl).apply_symm_apply
    ⟨owner s j i,(belongs hi hp).1⟩)

theorem covers (hi : i < s.m) (hj : j < s.n) (hp : 0 < s.p i j) :
    i ∈ (v (address hi hj hp)).machines := by
  change i ∈ support s j (idx s j (ix hi hj hp).val)
  rw [index_key]
  exact (belongs hi hp).2

theorem time_eq (hi : i < s.m) (hj : j < s.n) (hp : 0 < s.p i j) :
    (v (address hi hj hp)).duration = s.p i j :=
  (v (address hi hj hp)).time (covers hi hj hp)

theorem index_order (hi : i < s.m) (hl : l < s.m) (hj : j < s.n)
    (hp : 0 < s.p i j) (hu : 0 < s.p l j) (lt : i < l) :
    address hi hj hp = address hl hj hu ∨ ix hi hj hp < ix hl hj hu := by
  have a : ix hi hj hp ≤ ix hl hj hu := by
    exact ((keys s j).orderIsoOfFin rfl).symm.monotone
      (show (⟨owner s j i,(belongs hi hp).1⟩ : keys s j) ≤
        ⟨owner s j l,(belongs hl hu).1⟩ from Compression.order s j lt.le)
  rcases a.eq_or_lt with eq|strict
  · left; rw [address,address,eq]
  · exact Or.inr strict


end
end FlowShop.Whole

