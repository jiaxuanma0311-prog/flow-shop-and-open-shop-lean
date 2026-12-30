import T4.SoundBase

/-! The actual row descriptions imply all the constraints used by the
three-star decoder. In particular, v and w cannot denote the same job. -/

namespace FinalT4
variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V]
  {g : Formula C V} {s : Mac C V → Job C V → Nat} {x : V → Bool}

theorem Apart.unit_ne {a b : Nat} (h : Apart a 1 b 1) : a ≠ b := by
  unfold Apart at h
  omega

private theorem times_supply_link (h : Times g s 7)
    {o : Pos C} {d : Role} {m : Mac C V} {j : Job C V}
    (u : Edge g m (supply g o d) 1) (p : Edge g m j 3)
    (ne : m ≠ driver g o d) (nj : supply g o d ≠ j) :
    Link 1 (s (driver g o d) (supply g o d)) (s m j) (s m (supply g o d)) :=
  ⟨h.fin u, h.col u (supply_edge g o d) ne, h.row u p nj⟩

set_option maxHeartbeats 600000 in
theorem times_occ (h : Times g s 7) (b : Inputs g s x) (o : Pos C) :
    early (s (.a0 o) (.c0 o)) = lit x (g o.1 o.2) := by
  have a0 : Edge g (.a0 o) (.c0 o) 3 := by simp [Edge, edges, mLive]
  have b0 : Edge g (.b0 o) (.c0 o) 3 := by simp [Edge, edges, mLive]
  have a1 : Edge g (.mid o) (.a1 o) 3 := by simp [Edge, edges, mLive]
  have b1 : Edge g (.mid o) (.b1 o) 3 := by simp [Edge, edges, mLive]
  have a2 : Edge g (.a2 o) (.c2 o) 3 := by simp [Edge, edges, mLive]
  have b2 : Edge g (.b2 o) (.c2 o) 3 := by simp [Edge, edges, mLive]
  have t01 : Edge g (.b0 o) (.a1 o) 1 := by simp [Edge, edges, mLive]
  have t12 : Edge g (.a2 o) (.b1 o) 2 := by simp [Edge, edges, mLive]
  have u0 : Edge g (.a0 o) (supply g o .u) 1 := by simp [Edge, edges, mLive]
  have u2 : Edge g (.a2 o) (supply g o .u) 1 := by simp [Edge, edges, mLive]
  have v0 : Edge g (.b0 o) (supply g o .v) 1 := by simp [Edge, edges, mLive]
  have v2 : Edge g (.b2 o) (supply g o .v) 1 := by simp [Edge, edges, mLive]
  have w0 : Edge g (.b0 o) (supply g o .w) 1 := by simp [Edge, edges, mLive]
  have w2 : Edge g (.b2 o) (supply g o .w) 1 := by simp [Edge, edges, mLive]
  have vw : supply g o .v ≠ supply g o .w := by
    intro he
    cases (supply_inj g he).2
  obtain ⟨lu, eu⟩ := b o .u
  obtain ⟨lv, ev⟩ := b o .v
  obtain ⟨lw, ew⟩ := b o .w
  simp only [if_true] at eu
  refine Eq.trans (occ_sound lu lv lw ?_ ?_
    ⟨h.fin a0,h.fin b0,h.col a0 b0 (by simp)⟩
    ⟨h.fin a1,h.fin b1,h.row a1 b1 (by simp)⟩
    ⟨h.fin a2,h.fin b2,h.col a2 b2 (by simp)⟩
    ⟨h.fin t01,h.row t01 b0 (by simp),h.col t01 a1 (by simp)⟩
    ⟨h.fin t12,h.col t12 b1 (by simp),h.row t12 a2 (by simp)⟩
    (times_supply_link h u0 a0 ?_ (by simp [supply]))
    (times_supply_link h u2 a2 ?_ (by simp [supply]))
    (times_supply_link h v0 b0 ?_ (by simp [supply]))
    (times_supply_link h v2 b2 ?_ (by simp [supply]))
    (times_supply_link h w0 b0 ?_ (by simp [supply]))
    (times_supply_link h w2 b2 ?_ (by simp [supply]))
    (h.col u0 u2 (by simp)).unit_ne (h.col v0 v2 (by simp)).unit_ne
    (h.col w0 w2 (by simp)).unit_ne (h.row v0 w0 vw).unit_ne (h.row v2 w2 vw).unit_ne
    (h.row t01 v0 (by simp [supply])).unit_ne (h.row t01 w0 (by simp [supply])).unit_ne) eu
  · simpa [eu] using ev
  · simpa [eu] using ew
  all_goals unfold driver src; split <;> simp

theorem read_edge (g : Formula C V) (o : Pos C) :
    Edge g (.clause o.1) (.last o) 2 := by
  rcases o with ⟨c,i⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp [Edge, edges, mLive]

theorem times_window (h : Times g s 7) (b : Inputs g s x) (o : Pos C) :
    Window (lit x (g o.1 o.2)) (s (.clause o.1) (.last o)) := by
  have a0 : Edge g (.a0 o) (.c0 o) 3 := by simp [Edge, edges, mLive]
  have b0 : Edge g (.b0 o) (.c0 o) 3 := by simp [Edge, edges, mLive]
  have c : Edge g (.a0 o) (.first o) 2 := by simp [Edge, edges, mLive]
  have d : Edge g (.path o) (.first o) 4 := by simp [Edge, edges, mLive]
  have e : Edge g (.path o) (.last o) 2 := by simp [Edge, edges, mLive]
  have f := read_edge g o
  rw [← times_occ h b o]
  exact path_sound ⟨h.fin a0,h.fin b0,h.col a0 b0 (by simp)⟩
    (h.fin c) (h.fin d) (h.fin e) (h.fin f) (h.row a0 c (by simp))
    (h.col c d (by simp)) (h.row d e (by simp)) (h.col e f (by simp))

theorem times_nae (h : Times g s 7) (b : Inputs g s x) : NAE g := by
  refine ⟨x, fun c => ?_⟩
  have u := read_edge g (c,0)
  have v := read_edge g (c,1)
  have w := read_edge g (c,2)
  exact clause_sound (times_window h b (c,0)) (times_window h b (c,1))
    (times_window h b (c,2)) (h.row u v (by simp)) (h.row u w (by simp)) (h.row v w (by simp))

end FinalT4

