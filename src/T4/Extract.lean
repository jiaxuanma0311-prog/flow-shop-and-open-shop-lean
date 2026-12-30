import T4.Bridge
import T4.OccGlobal
import T4.Chain

namespace FinalT4
variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V)
  {m : Mac C V} {j : Job C V} {p T : Nat}

theorem edge_data (he : Edge g m j p) : ∃ hj : jLive g j,
    raw g ⟨m,he.1⟩ ⟨j,hj⟩ = p ∧ 0 < p := by
  let x : V → Bool := fun _ => false
  have h := all_eight g x
  have ha := he.2
  rw [← erase_rows g x true] at ha
  obtain ⟨⟨a,r,t⟩,hr,eq⟩ := List.mem_map.mp ha
  change (a,r) = (j,p) at eq
  cases eq
  obtain ⟨hj,hv⟩ := (row_exact g x true h ⟨m,he.1⟩).1 j p t hr
  refine ⟨hj,?_,((rows_ok g x true h m).2.1 _ hr).1⟩
  exact (raw_eq g x true _ _).trans (congrArg Prod.fst hv)

open Classical in
noncomputable def pull (s : M g → J g → Nat) (m : Mac C V) (j : Job C V) :=
  if hm : mLive g m then if hj : jLive g j then s ⟨m,hm⟩ ⟨j,hj⟩ else 0 else 0

omit [DecidableEq C] in
theorem pull_eq (s : M g → J g → Nat) (hm : mLive g m) (hj : jLive g j) :
    pull g s m j = s ⟨m,hm⟩ ⟨j,hj⟩ := by rw [pull,dif_pos hm,dif_pos hj]

theorem pull_times {s} (h : Schedule (raw g) T s) : Times g (pull g s) T := by
  constructor
  · intro m j p e
    obtain ⟨hj,eq,hp⟩ := edge_data g e
    rw [pull_eq g s e.1 hj]
    simpa only [eq] using h.fin ⟨m,e.1⟩ ⟨j,hj⟩ (by rw [eq]; exact hp)
  · intro m j l p q e f ne
    obtain ⟨hj,eq,hp⟩ := edge_data g e
    obtain ⟨hl,eq',hq⟩ := edge_data g f
    rw [pull_eq g s e.1 hj,pull_eq g s f.1 hl]
    simpa only [eq,eq'] using h.row ⟨m,e.1⟩ ⟨j,hj⟩ ⟨l,hl⟩
      (fun he => ne (congrArg Subtype.val he)) (by rw [eq]; exact hp) (by rw [eq']; exact hq)
  · intro m n j p q e f ne
    obtain ⟨hj,eq,hp⟩ := edge_data g e
    obtain ⟨_,eq',hq⟩ := edge_data g f
    rw [pull_eq g s e.1 hj,pull_eq g s f.1 hj]
    simpa only [eq,eq'] using h.col ⟨j,hj⟩ ⟨m,e.1⟩ ⟨n,f.1⟩
      (fun he => ne (congrArg Subtype.val he)) (by rw [eq]; exact hp) (by rw [eq']; exact hq)

theorem sound_raw (h : Feasible (raw g) T) (ht : T ≤ 7) : NAE g := by
  obtain ⟨s,hs⟩ := h
  have h7 : Times g (pull g s) 7 :=
    pull_times g ⟨fun m j hp => (hs.fin m j hp).trans ht,hs.row,hs.col⟩
  obtain ⟨x,hx⟩ := times_inputs h7
  exact times_nae h7 hx

theorem six_raw [Nonempty V] (h : NAE g) : Best (raw g) 6 := by
  obtain ⟨x,hx⟩ := h
  exact ⟨⟨_,schedule_raw g x false (fun c => Or.inr (hx c))⟩,
    fun _ ht => times_lower (pull_times g ht.choose_spec)⟩

theorem eight_raw (h : ¬NAE g) : Best (raw g) 8 := by
  let x : V → Bool := fun _ => false
  refine ⟨⟨_,schedule_raw g x true (all_eight g x)⟩,?_⟩
  intro T ht
  by_contra hu
  exact h (sound_raw g ht (by omega))

end FinalT4
