import RouteTable

open Finset
namespace SharpFlow.Choices
variable {n P : ℕ} (a : Choices n P)

/-- Enumerate every private machine once. The lists use the specified
    path length directly, without enumerating a larger rectangular box. -/
def roster : List Visit :=
  (List.range n).flatMap fun j => (List.range P).flatMap fun i =>
    (List.range P).flatMap fun k => (List.range (4^(P-a.exp j i k))).map (Visit.mk j i k)

theorem mem_roster (v : Visit) : v ∈ a.roster ↔ v ∈ a.events := by
  cases v
  simp [roster,a.mem,power]

private theorem partitioned (f : ℕ → List Visit) (π : Visit → ℕ) (d : ℕ)
    (h : ∀ x v, v ∈ f x → π v = x) (u : ∀ x, (f x).Nodup) :
    ((List.range d).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x _ => u x, List.pairwise_lt_range.imp ?_⟩
  intro x y xy v hx hy
  exact xy.ne ((h _ _ hx).symm.trans (h _ _ hy))

theorem roster_nodup : a.roster.Nodup := by
  unfold roster
  apply partitioned _ Visit.job
  · intro j v hv
    simp only [List.mem_flatMap,List.mem_map] at hv
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hv
    rfl
  intro j
  apply partitioned _ Visit.layer
  · intro i v hv
    simp only [List.mem_flatMap,List.mem_map] at hv
    obtain ⟨_,_,_,_,rfl⟩ := hv
    rfl
  intro i
  apply partitioned _ Visit.inner
  · intro k v hv
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    rfl
  intro k
  exact List.nodup_range.map (by intro x y h; exact congrArg Visit.num h)

theorem roster_length : a.roster.length = a.count := by
  have e : a.roster.toFinset = a.events := by ext v; simp [a.mem_roster]
  rw [← List.toFinset_card_of_nodup a.roster_nodup,e,count,keys,card_image_iff.mpr a.key_injective]

/-- Sort visits lexicographically by their mixed radix keys. -/
def ordered : List Visit := a.roster.insertionSort (fun x y => a.key x ≤ a.key y)

theorem mem_ordered (v : Visit) : v ∈ a.ordered ↔ v ∈ a.events :=
  (List.perm_insertionSort _ _).mem_iff.trans (a.mem_roster v)

theorem ordered_eq : a.ordered = (List.range a.count).map a.record := by
  let r := fun x y => a.key x ≤ a.key y
  letI : IsTrans Visit r := ⟨fun _ _ _ => le_trans⟩
  letI : IsTotal Visit r := ⟨fun _ _ => le_total _ _⟩
  letI : DecidableRel r := fun x y => inferInstanceAs (Decidable (a.key x ≤ a.key y))
  let s := fun x y => a.key x < a.key y
  letI : IsIrrefl Visit s := ⟨fun _ => lt_irrefl _⟩
  letI : IsAntisymm Visit s := ⟨fun _ _ h g => False.elim (lt_asymm h g)⟩
  have h : a.ordered.Pairwise r := List.sorted_insertionSort r a.roster
  have u : a.ordered.Nodup := (List.perm_insertionSort r a.roster).nodup_iff.mpr a.roster_nodup
  apply List.Sorted.eq_of_mem_iff (r := s)
  · apply List.Pairwise.imp_of_mem _ (h.and u)
    rintro x y hx hy ⟨le,ne⟩
    exact lt_of_le_of_ne le fun e => ne (a.key_injective ((a.mem_ordered _).mp hx)
      ((a.mem_ordered _).mp hy) e)
  · rw [List.Sorted,List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun hi hk lt =>
      (a.order (List.mem_range.mp hi) (List.mem_range.mp hk)).mpr lt
  intro v
  rw [a.mem_ordered,List.mem_map]
  constructor
  · intro hv
    obtain ⟨h,e⟩ := a.locate hv
    exact ⟨_,List.mem_range.mpr h,e⟩
  rintro ⟨i,h,rfl⟩
  exact (a.get (List.mem_range.mp h)).1

end SharpFlow.Choices
