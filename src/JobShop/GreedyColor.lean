import JobShop.Greedy
import JobShop.AssignTags
import JobShop.Bool

/-! Feed the actual co-occurrence graph to the first-passing color scan.
The two copies of the palette put every variable before every clause. -/
namespace JS.Greedy
open Finset JS.Assign JS.BoolSys JS.Asympt
open scoped Classical
noncomputable section

section Graph
variable {R B I O J : Type} {D U m d : ℕ}
variable [Fintype R] [Fintype B] [Fintype I] [Fintype O]
def graph (read : R → Finset B) (obj : B → O)
    (P : I → Fin m → J → Equiv.Perm J) (f : I → R ⊕ B → Word J d)
    : I × O → Finset (I × O) :=
  let touchObj (u : I × O) := (univ.filter fun b => u.2 = obj b).biUnion
      (exposure read (P u.1) (f u.1))
  let jobObj (x : J) := univ.biUnion fun i =>
    (used read (P i) (f i) x).image (fun b => (i,obj b))
  fun u => (touchObj u).biUnion jobObj

theorem graph_ok (read : R → Finset B) (obj : B → O)
    (P : I → Fin m → J → Equiv.Perm J) (f : I → R ⊕ B → Word J d)
    (degree : ∀ b, (univ.filter fun r => b ∈ read r).card ≤ D)
    (fiber : ∀ b, (univ.filter fun c => obj b = obj c).card ≤ 27)
    (load : ∀ i x, (used read (P i) (f i) x).card ≤ U) :
    let color := (coloring (graph read obj P f)
      (Incidence D m d * U * Fintype.card I)).table
    ∀ i j x b c, b ∈ used read (P i) (f i) x → c ∈ used read (P j) (f j) x →
        color (i,obj b) = color (j,obj c) → (i,obj b) = (j,obj c) := by
  let touchObj (u : I × O) := (univ.filter fun b => u.2 = obj b).biUnion
      (exposure read (P u.1) (f u.1))
  let jobObj (x : J) := univ.biUnion fun i =>
    (used read (P i) (f i) x).image (fun b => (i,obj b))
  have he : ∀ x u, u ∈ jobObj x ↔ x ∈ touchObj u := by
    rintro x ⟨i,o⟩
    simp only [jobObj,touchObj,mem_biUnion,mem_univ,true_and,mem_image,Prod.mk.injEq,
      mem_filter,exposure_iff]
    exact ⟨by rintro ⟨j,b,h,rfl,rfl⟩; exact ⟨b,rfl,h⟩,
      by rintro ⟨b,rfl,h⟩; exact ⟨_,b,h,rfl,rfl⟩⟩
  have ht : ∀ u, (touchObj u).card ≤ Incidence D m d := by
    intro u
    have ho : (univ.filter fun b => u.2 = obj b).card ≤ 27 := by
      by_cases h : ∃ b, u.2 = obj b
      · obtain ⟨b,hb⟩ := h
        rw [hb]; exact fiber b
      push_neg at h
      simp [h]
    exact (card_biUnion_le_card_mul _ _ _ (fun b _ => exposure_size read degree _ _ b)).trans
      (Nat.mul_le_mul_right _ ho)
  have hj : ∀ x, (jobObj x).card ≤ U * Fintype.card I := by
    intro x
    rw [mul_comm,← card_univ]
    exact card_biUnion_le_card_mul _ _ _ (fun i _ => card_image_le.trans (load i x))
  let N (u : I × O) := (touchObj u).biUnion jobObj
  have hs : ∀ u v, v ∈ N u → u ∈ N v := by
    intro u v h
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨x,(he _ _).mp hv,(he _ _).mpr hx⟩
  have hd : ∀ u, (N u).card ≤ Incidence D m d * U * Fintype.card I := by
    intro u
    rw [mul_assoc]
    exact (card_biUnion_le_card_mul _ _ _ (fun x _ => hj x)).trans (Nat.mul_le_mul_right _ (ht u))
  have hcl := coloring_ok N hs hd
  intro cl
  intro i j x b c hb hc
  apply hcl
  exact mem_biUnion.mpr ⟨x,(he _ _).mp (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image.mpr ⟨b,hb,rfl⟩⟩),
    mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨c,hc,rfl⟩⟩⟩

end Graph

variable {V E : Type} {φ : E → Clause V} {Δ m g d : ℕ}
variable [Fintype E] [Fintype V] [NeZero g]
variable (f : Allocation m g d φ)
def paletteSize (Δ m d M g : ℕ) :=
  Incidence (deg Δ) m d * (loadFactor (deg Δ) m d * M / g) * Fintype.card (Copy m)

def palette (Δ : ℕ) (hg : ∃ t, g = 1 + t * m.factorial) :=
  coloring (graph reads (obj (φ := φ))
    (fun c => delegates hg (lhs c) (rhsGroup c) (apart c)) f)
    (paletteSize Δ m d (Fintype.card E) g)

def digits (Δ : ℕ) (hg : ∃ t, g = 1 + t * m.factorial) :
    Position (Copy m) V E (positionsCount Δ m d (Fintype.card E) g) :=
  splitColor (palette f Δ hg).table

set_option maxHeartbeats 800000 in
theorem digits_ok (hg : ∃ t, g = 1 + t * m.factorial)
    (ho : OccBound φ Δ) (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (bal : BalancedCopies f Δ) :
    Colored f (digits f Δ hg) ∧ Earlier (digits f Δ hg) := by
  let D := deg Δ
  have hd : 0 < D := deg_pos Δ
  have degree : ∀ b, (univ.filter fun r => b ∈ reads (φ := φ) r).card ≤ D :=
    fun b => (bit_degree ho b).trans (by unfold D deg; omega)
  let P := fun c : Copy m => delegates hg (lhs c) (rhsGroup c) (apart c)
  have hl : ∀ c x, (used reads (P c) (f c) x).card ≤
      loadFactor D m d * Fintype.card E / g := by
    intro c x
    apply (Nat.le_div_iff_mul_le (NeZero.pos g)).mpr
    exact (used_bound reads (f c) (bal c) (by omega) (fun r => (mem_Icc.mp (reads_card r)).2)
      (occurs_all cover) (apart c) hg x).trans (le_of_eq (by unfold loadFactor Budget; ring))
  have hu : ∀ j c b, need f j c b → b ∈ used reads (P c) (f c) j.2 := by
    intro j c b hb
    simp only [used,mem_filter,mem_univ,true_and]
    by_cases h : lhs c = j.1
    · obtain ⟨r,hr,hx⟩ := needed_left f hg h hb
      exact Or.inr ⟨r,direct_sub r hr,hx⟩
    · exact Or.inl (needed_right f hg h hb)
  letI : DecidableEq (V ⊕ E) := fun _ _ => Classical.propDecidable _
  have hf : ∀ b : Bit φ, (univ.filter fun c : Bit φ => obj b = obj c).card ≤ 27 := by
    intro b
    simpa [relB] using relB_degree b
  letI : DecidableEq (Bit φ) := fun _ _ => Classical.propDecidable _
  have hdg : ∀ b : Bit φ, (univ.filter fun r : Row φ => b ∈ reads r).card ≤ D := by
    intro b
    apply le_trans _ (degree b)
    exact card_le_card (by intro r hr; simpa using hr)
  have hcl := graph_ok (D := D) (U := loadFactor D m d * Fintype.card E / g)
    (reads (φ := φ)) (obj (φ := φ)) P f hdg hf hl
  let cl := (palette f Δ hg).table
  refine ⟨?_,split_earlier cl⟩
  rintro j c o c' o' ⟨b,hb,rfl⟩ ⟨b',hb',rfl⟩ he
  exact Prod.mk.inj (hcl c c' j.2 b b' (hu j c b hb) (hu j c' b' hb') (split_eq cl c c' (obj b) (obj b') he))


theorem palette_cost (hg : ∃ t, g = 1 + t * m.factorial)
    (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (hM : g ≤ Fintype.card E) (Δ : ℕ) :
    let M := Fintype.card E
    let L := 4 * Fintype.card (Copy m)
    let H := digitsBound (deg Δ) m d
    (palette f Δ hg).trials ≤ L * H * M^2 ∧
    (palette f Δ hg).pairs ≤ L^2 * H * M^3 := by
  let M := Fintype.card E
  let L := 4 * Fintype.card (Copy m)
  let H := digitsBound (deg Δ) m d
  have vo : Fintype.card (Copy m × (V ⊕ E)) ≤ L * M := by
    rw [Fintype.card_prod,Fintype.card_sum]
    have bound : Fintype.card V + Fintype.card E ≤ 4 * M := by
      have := variables_bound cover
      unfold M; omega
    exact (Nat.mul_le_mul_left _ bound).trans (le_of_eq (by unfold L; ring))
  have hn : paletteSize Δ m d M g + 1 ≤ H * M := by
    have h := positionsCount_bound (Δ := Δ) (m := m) (d := d) hM
    exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right _ (NeZero.pos g)).trans h)
  unfold palette
  obtain ⟨ht,hp⟩ := color_counts (graph reads (obj (φ := φ))
    (fun c => delegates hg (lhs c) (rhsGroup c) (apart c)) f) (paletteSize Δ m d M g)
  refine ⟨ht.le.trans ((Nat.mul_le_mul vo hn).trans ?_),
    hp.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left vo 2) hn).trans ?_)⟩ <;>
    exact le_of_eq (by unfold L H M; ring)

end
end JS.Greedy
