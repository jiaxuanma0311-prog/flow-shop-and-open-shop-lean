import T2.PathCells
import T2.PathLaw

namespace FinalT2.Path
variable {P n b l : ℕ} {v x : Node} {r : Record} {a : ℚ}

theorem segment_trail (go : ¬v.stop) (e : Endpoint (g P) v x)
    (m : (r,a) ∈ segment P n b v x l) :
    Trail P n v b x r.rev.reverse (b+l) r.now := by
  induction l generalizing r a with
  | zero =>
    simp [segment] at m
    obtain ⟨rfl,rfl⟩ := m
    exact .nil e le_rfl
  | succ l ih =>
    rw [segment] at m
    obtain ⟨y,u,t,h,k⟩ := bind_source m
    have yh := ih h
    have ye := yh.bounds.2.2
    obtain ⟨q,w,k',f,s⟩ := bind_source k
    obtain ⟨qe,step,_⟩ := transition_support ye go f
    rw [← Nat.add_assoc]
    split at s
    · simp at s
      obtain ⟨rfl,rfl⟩ := s
      simpa only [List.append_nil] using yh.append (Trail.nil ye (Nat.le_succ (b+l)))
    · rename_i ne
      obtain ⟨i,_,eq⟩ := List.mem_map.mp s
      simp at eq; obtain ⟨rfl,rfl⟩ := eq
      simp only [List.reverse_cons]
      exact yh.append (.cons ye (Nat.lt_succ_self _) (step.resolve_left ne) (.nil qe le_rfl))

theorem next_trail (hp : 2 ≤ P) (u n : ℕ) (go : ¬v.stop)
    (H : History) (i : Fin (segments P hp))
    (h : Trail P n v 0 x H.events (tick P hp n i.val) H.now) :
    let a := nextSegment P hp u n v H i
    Trail P n v 0 x a.events (tick P hp n (i.val+1)) a.now := by
  have h₁ := h.bounds.2.2
  obtain ⟨w,m⟩ := pick_support (2^recordBits P)
    (segmentLaw P n (tick P hp n i.val) (tick P hp n (i.val+1)-tick P hp n i.val) v H.now
      (decide (i.val+1=segments P hp))) (drawSegment P hp u i) (final_total go h₁)
  obtain ⟨a,s⟩ := final_support (r:=_) (p:=_) m
  have u := segment_trail go h₁ s
  have le : tick P hp n i.val ≤ tick P hp n (i.val+1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))
  rw [Nat.add_sub_of_le le] at u
  exact h.append u

theorem decode_trail (hp : 2 ≤ P) (u n : ℕ) (go : ¬v.stop) :
    let H := decode P hp v u n
    Trail P n v 0 (first (g P) v u) H.events (n-1) H.now := by
  let st : History := ⟨first (g P) v u,[],0⟩
  let f (H : History) (i : ℕ) := if hi : i < segments P hp then
    nextSegment P hp u n v H ⟨i,hi⟩ else H
  have scan (k : ℕ) (lim : k ≤ segments P hp) :
      let H := (List.range k).foldl f st
      Trail P n v 0 st.now H.events (tick P hp n k) H.now := by
    induction k with
    | zero => exact .nil (first_is_endpoint _ _ _) (Nat.zero_le _)
    | succ k ih =>
      have le : k < segments P hp := lim
      rw [List.range_succ,List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil,f,dif_pos le]
      exact next_trail hp u n go _ ⟨k,le⟩ (ih le.le)
  have pos : 0 < segments P hp := by
    by_contra! h
    have l : root P 3 (by decide) hp = 0 := Nat.eq_zero_of_le_zero h
    have j := (root_spec P 3 (by decide) hp).1
    rw [l,zero_pow (by decide : denominator ≠ 0)] at j
    exact (not_lt_of_ge j) (pow_pos (by omega) _)
  have ready := scan _ le_rfl
  rw [←List.map_coe_finRange,List.foldl_map,show tick P hp n (segments P hp) = n-1 by
      unfold tick; rw [Nat.mul_div_cancel _ pos]] at ready
  simp only [f,Fin.isLt,dif_pos,Fin.eta] at ready
  exact ready

#print axioms decode_trail
end FinalT2.Path

