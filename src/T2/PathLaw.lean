import T2.PathGenerator

namespace FinalT2.Path
variable {α β : Type}

theorem E_unit (d : LawQ α) : E d (fun _ => 1) = total d := by
  simp [E,total]

theorem E_same (d : LawQ α) (f g : α → ℚ) (agree : ∀ x w, (x,w) ∈ d → f x = g x) :
    E d f = E d g := by
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  rw [agree x.1 x.2 hx]

theorem total_bind [DecidableEq β] (d : LawQ α) (f : α → LawQ β)
    (ok : ∀ a w, (a,w) ∈ d → total (f a) = 1) :
    total (bindQ d f) = total d := by
  rw [← E_unit, E_bind, ← E_unit d]
  exact E_same _ _ _ fun a w ha => (E_unit _).trans (ok a w ha)

theorem port_total (P : ℕ) (f : ℕ → α) : total (withPort P f) = 1 := by
  have p : (countRows P : ℚ) ≠ 0 := by unfold countRows; positivity
  simp [total,withPort,Function.comp_def,mul_inv_cancel₀ p]

theorem advance_total {P n j : ℕ} {v : Node} {r : Record} (go : ¬v.stop)
    (e : Endpoint (g P) v r.now) : total (advance P n j v r) = 1 := by
  rw [advance,total_bind,transition_total e go]
  intro a w _
  split
  · simp [total]
  · exact port_total _ _

theorem segment_total {P n b l : ℕ} {v x : Node} (go : ¬v.stop)
    (e : Endpoint (g P) v x) : total (segment P n b v x l) = 1 := by
  induction l with
  | zero => simp [segment,total]
  | succ l ih =>
    rw [segment,total_bind,ih]
    exact fun _ _ h => advance_total go (segment_endpoint go e h)

theorem final_total {P n b l : ℕ} {v x : Node} {last : Bool} (go : ¬v.stop)
    (e : Endpoint (g P) v x) : total (segmentLaw P n b l v x last) = 1 := by
  rw [segmentLaw,total_bind,segment_total go e]
  intro _ _ _
  split
  · exact port_total _ _
  · simp [total]

theorem pick_support [Inhabited α] (m : ℕ) (d : LawQ α) (r : ℕ) (one : total d = 1) :
    ∃ w, (pick m d r,w) ∈ d := by
  let kept := d.filter (fun x => decide (0 < x.2))
  have hx : kept ≠ [] := by
    intro empty
    have h : ∀ z ∈ d, z.2 ≤ 0 := by
      intro z hz
      by_contra! h
      have e : z ∈ kept := List.mem_filter.mpr ⟨hz,decide_eq_true h⟩
      rw [empty] at e
      simp at e
    have neg : total d ≤ 0 := by
      clear one empty kept
      induction d with
      | nil => simp [total]
      | cons z l ih =>
        have a := h z (by simp)
        have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp only [total,List.map_cons,List.sum_cons] at *
        linarith
    linarith
  let u := kept.head?.map Prod.fst
  have f : ∃ w, (u.getD default,w) ∈ d := by
    have mem := (List.mem_filter.mp (List.head_mem hx)).1
    refine ⟨(kept.head hx).2,?_⟩
    rw [show u = some (kept.head hx).1 by unfold u; rw [List.head?_eq_head hx]; rfl]
    exact mem
  have walk (l : LawQ α) (a : ℕ) (sub : l ⊆ d) : ∃ w, (pick.choose m u l a,w) ∈ d := by
    induction l generalizing a with
    | nil => exact f
    | cons z l ih =>
      obtain ⟨x,y⟩ := z
      rw [pick.choose]
      split
      · exact ⟨y,sub (by simp)⟩
      · exact ih _ (fun _ h => sub (List.mem_cons_of_mem _ h))
  exact walk d r (fun _ h => h)

theorem final_support {P n b l : ℕ} {v x : Node} {last : Bool} {r : Record} {p : ℕ} {w : ℚ}
    (m : ((r,p),w) ∈ segmentLaw P n b l v x last) : ∃ a, (r,a) ∈ segment P n b v x l := by
  obtain ⟨a,u,y,h,k⟩ := bind_source m
  split at k
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp k
    simp at eq; exact ⟨u,eq.1.1 ▸ h⟩
  · simp at k; exact ⟨u,k.1.1 ▸ h⟩

theorem next_endpoint {P : ℕ} {v : Node} (hp : 2 ≤ P) (u n : ℕ)
    (go : ¬v.stop) (H : History) (i : Fin (segments P hp))
    (h : Endpoint (g P) v H.now) : Endpoint (g P) v (nextSegment P hp u n v H i).now := by
  unfold nextSegment
  simp only
  obtain ⟨w,m⟩ := pick_support (2^recordBits P)
    (segmentLaw P n (tick P hp n i.val) (tick P hp n (i.val+1)-tick P hp n i.val) v H.now
      (decide (i.val+1=segments P hp))) (drawSegment P hp u i) (final_total go h)
  obtain ⟨a,s⟩ := final_support (r:=_) (p:=_) m
  exact segment_endpoint go h s

theorem decode_endpoint {P : ℕ} {v : Node} (hp : 2 ≤ P) (u n : ℕ)
    (go : ¬v.stop) : Endpoint (g P) v (decode P hp v u n).now := by
  have step (l : List (Fin (segments P hp))) (H : History)
      (h : Endpoint (g P) v H.now) :
      Endpoint (g P) v (l.foldl (nextSegment P hp u n v) H).now := by
    induction l generalizing H with
    | nil => exact h
    | cons i l ih => exact ih _ (next_endpoint hp u n go H i h)
  exact step _ _ (first_is_endpoint _ _ _)

#print axioms final_total
#print axioms decode_endpoint
end FinalT2.Path

