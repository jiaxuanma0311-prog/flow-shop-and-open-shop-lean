import JobShop.AssignColor
import JobShop.BoolMeeting

/-! Interface to the actual recurrence rows, copied incidence grids, and
queries.  Constants are explicit and independent of the number of clauses. -/
namespace JS.Assign
open Finset JS.BoolSys
open scoped Classical
noncomputable section

variable {V E : Type} {φ : E → Clause V} {D m g d p : ℕ}
variable [Fintype E] [Fintype V] [NeZero g]

def loadFactor (D m d : ℕ) := (30 + m*25*d) * Budget d (8*D) 1
def queryFactor (D m d : ℕ) := Fintype.card (Copy m) * (25 * d * Budget d (8*D) 1)
def ncolors (D m d M g : ℕ) :=
  Incidence D m d * (loadFactor D m d * M / g) * Fintype.card (Copy m) + 1
def digitsBound (D m d : ℕ) :=
  2 * (Incidence D m d * loadFactor D m d * Fintype.card (Copy m) + 1)

omit [NeZero g] in
theorem digits_bound {M : ℕ} (hg : g ≤ M) :
    (ncolors D m d M g + ncolors D m d M g) * g ≤ digitsBound D m d * M := by
  let L := loadFactor D m d
  let I := Incidence D m d
  let c := Fintype.card (Copy m)
  have h := Nat.mul_le_mul_left (I * c) (Nat.div_mul_le_self (L*M) g)
  change (I * (L*M/g) * c + 1 + (I * (L*M/g) * c + 1)) * g ≤ 2 * (I * L * c + 1) * M
  nlinarith only [h,hg]

variable (f : Allocation m g d φ)

theorem queries (hd : 0 < D)
    (bal : ∀ c, Balanced (Fintype.card E) (8*D) (wordrow reads (f c)))
    (s : Meeting g) [Fintype (Query f s)] :
    Fintype.card (Query f s) * g^2 ≤ queryFactor D m d * Fintype.card E := by
  letI : DecidableEq (Copy m × Row φ × Bit φ) := fun _ _ => Classical.propDecidable _
  let t (c : Copy m) := (compared reads (f c) (job (lhs c) s) (job (rhsGroup c) s)).image
    (fun p => (c,p))
  have sub : (univ : Finset (Query f s)).image Subtype.val ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨⟨⟨c,r,b⟩,hq⟩,_,rfl⟩ := mem_image.mp hx
    apply mem_biUnion.mpr
    refine ⟨c,mem_univ _,mem_image.mpr ⟨(r,b),?_,rfl⟩⟩
    simpa only [compared,holders,mem_image,mem_filter,mem_univ,true_and,queried] using hq
  have hsub := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective,card_univ] at hsub
  apply (Nat.mul_le_mul_right _ hsub).trans
  have h : ∀ c, (t c).card * g^2 ≤ 25*d*Budget d (8*D) (Fintype.card E) := by
    intro c
    apply (Nat.mul_le_mul_right _ card_image_le).trans
    have upper := compared_bound reads (f c) (bal c) (by omega)
      (fun r => (mem_Icc.mp (reads_card r)).2) (job (lhs c) s) (job (rhsGroup c) s)
    rwa [ZMod.card] at upper
  apply (union_weight univ t (fun c _ => h c)).trans
  rw [card_univ]
  exact le_of_eq (by unfold queryFactor Budget; ring)

def splitColor (cl : Copy m × (V ⊕ E) → Fin p) : Position (Copy m) V E (p+p) :=
  fun c o => match o with
    | .inl v => ⟨(cl (c,.inl v)).val, by omega⟩
    | .inr e => ⟨p + (cl (c,.inr e)).val, by omega⟩

omit [Fintype E] [Fintype V] in
theorem split_earlier (cl : Copy m × (V ⊕ E) → Fin p) :
    Earlier (splitColor cl) := by
  intro c v e
  simp only [splitColor,Fin.lt_def]
  omega

omit [Fintype E] [Fintype V] in
theorem split_eq (cl : Copy m × (V ⊕ E) → Fin p) (c c' : Copy m) (o o' : V ⊕ E)
    (he : splitColor cl c o = splitColor cl c' o') : cl (c,o) = cl (c',o') := by
  apply Fin.ext
  have hh := congrArg Fin.val he
  cases o <;> cases o' <;> simp only [splitColor] at hh <;> omega

set_option maxHeartbeats 800000 in
theorem positions (hg : ∃ t, g = 1 + t * m.factorial) (hd : 0 < D)
    (degree : ∀ b, (univ.filter fun r => b ∈ reads (φ := φ) r).card ≤ D)
    (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (bal : ∀ c, Balanced (Fintype.card E) (8*D) (wordrow reads (f c))) :
    let p := ncolors D m d (Fintype.card E) g
    ∃ pos : Position (Copy m) V E (p+p), Colored f pos ∧ Earlier pos := by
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
  obtain ⟨cl,hcl⟩ := color (D := D) (U := loadFactor D m d * Fintype.card E / g)
    (reads (φ := φ)) (obj (φ := φ)) P f hdg hf hl
  refine ⟨splitColor cl,?_,split_earlier cl⟩
  rintro j c o c' o' ⟨b,hb,rfl⟩ ⟨b',hb',rfl⟩ he
  exact Prod.mk.inj (hcl c c' j.2 b b' (hu j c b hb) (hu j c' b' hb') (split_eq cl c c' (obj b) (obj b') he))

end
end JS.Assign
