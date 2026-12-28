import CurrentCostCertified
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000


namespace Material
variable {s : Shop} {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {ω M : ℝ} (o : Solver ω M) (d : Cuts s k I) (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)
  (x : ℕ → I → ℤ) (j : Fin (roundsFor k))

abbrev Column (s : Shop) (k : ℕ) := Fin s.n × Fin (168*k+1)

def tag (i : I) : ℕ × ℕ :=
  ((d.item i).job,(trace (Greedy.value d j.val (d.item i).job) ((d.item i).lo+1)).1.1)

def code (t : Source I) :=
  (pack (hitTest d x j.val t) univ.toList).1

def tagOf (b : Column s k) : ℕ × ℕ := (b.1,b.2)

/-- A scatter into a row of the dense matrix. Columns are represented
    by the two saved integers (job,prefix counter). Accumulating over
    items describes a single pass over i with one indexed update per hit. -/
def entry (t : Source I) (b : ℕ × ℕ) :=
  ∑ i, if tag d j i = b ∧ hitTest d x j.val t i then
    (3/5:ℝ)^(j.val-itemExponent d i) * ratio (B s) k (d.item i).p else 0

omit [DecidableEq I] in
theorem tag_eq (i : I) :
    tag d j i = tagOf ((data d hk area).block j.val i) := by
  exact Prod.ext rfl (tag_checked d hk area j.isLt i).symm

theorem tag_injective : Function.Injective (tagOf (s:=s) (k:=k)) :=
  fun _ _ eq => Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

/-- The exact set of keys and number of distinct keys agree with the
    row/column domains of the sole oracle call. -/
theorem dimensions (run : follows o d hk area x) :
    let u := data d hk area
    let a := actual u j.val (x (j.val+1))
    let keys := (sources u j.val).image (code d x j)
    keys = (rows a).image key ∧ keys.card = (rows a).card ∧
    univ.image (tag d j) = (cols a).image tagOf ∧
    (univ.image (tag d j)).card = (cols a).card := by
  intro u a keys
  have er : keys = (rows a).image key := by
    unfold keys a
    rw [←rows_exact,image_image]
    apply image_congr
    intro t _
    rw [code,packed_support o d hk area run j t]
    rfl
  have ec : univ.image (tag d j) = (cols a).image tagOf := by
    unfold cols
    rw [image_image]
    exact image_congr fun i _ => tag_eq d hk area j i
  rw [er,ec,card_image_of_injective _ key_injective,card_image_of_injective _ tag_injective]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Every representative of a packed key scatters the same dense row.
    This checks the actual entries read by the oracle, including zeroes. -/
theorem dense (run : follows o d hk area x) (t : Source I)
    (ht : t ∈ sources (data d hk area) j.val) (r : Finset I)
    (same : code d x j t = key r) (b : Column s k) :
    entry d x j t (tagOf b) =
      matrix (actual (data d hk area) j.val (x (j.val+1))) r b := by
  let u := data d hk area
  let v := x (j.val+1)
  have eq : support u v t = r := by
    rw [code,packed_support o d hk area run j t] at same
    exact key_injective same
  subst r
  have mem : support u v t ∈ rows (actual u j.val v) := by
    rw [←rows_exact]; exact mem_image_of_mem _ ht
  unfold entry matrix
  apply sum_congr rfl
  intro i _
  have c : tag d j i = tagOf b ↔ u.block j.val i = b := by
    rw [tag_eq d hk area j i]
    exact tag_injective.eq_iff
  have e : (tag d j i = tagOf b ∧ hitTest d x j.val t i = true) ↔
      occurs (actual u j.val v) (support u v t) b i :=
    and_congr c ((tests o d hk area run j t i).trans (membership u v j.val mem i).symm)
  exact if_congr e rfl rfl

/-- Single-key processing for the two variants. The new theorem adds
    implementation identities, independently of the approximation bound. -/
theorem replay (km : k ≤ s.m) :
    let y := history o d hk area
    let u := data d hk area
    let a := actual u j.val (y (j.val+1))
    let keys := (sources u j.val).image (code d y j)
    keys.card = (rows a).card ∧ (univ.image (tag d j)).card = (cols a).card ∧
      ∀ r ∈ rows a, ∃ t ∈ sources u j.val, code d y j t = key r ∧
        ∀ b, entry d y j t (tagOf b) = matrix a r b := by
  intro y u a keys
  have run := history_ok o d hk area km
  obtain ⟨er,hr,_,hc⟩ := dimensions o d hk area y j run
  refine ⟨hr,hc,?_⟩
  intro r h
  have er' : keys = (rows a).image key := er
  have p : key r ∈ keys := by rw [er']; exact mem_image_of_mem key h
  obtain ⟨t,ht,same⟩ := mem_image.mp p
  exact ⟨t,ht,same,dense o d hk area y j run t ht r same⟩

end Material
end
end CurrentUpper.Charged

#print axioms CurrentUpper.Charged.Material.replay

