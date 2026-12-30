import T4.Sat

namespace FinalT4
variable {C V : Type}

theorem sat_three (f : Formula C V) : SAT f ↔ ∃ x : V → Bool, ∀ c,
    lit x (f c 0) = true ∨ lit x (f c 1) = true ∨ lit x (f c 2) = true := by
  have empty (P : Fin 0 → Prop) : (∃ i, P i) ↔ False :=
    ⟨fun ⟨i,_⟩ => Fin.elim0 i,False.elim⟩
  simp only [SAT, Fin.exists_fin_succ, empty, or_false]
  rfl

theorem mixed_flip (a b c : Bool) : Mixed (!a) (!b) (!c) ↔ Mixed a b c := by
  simp [Mixed]

theorem lit_flip (x : V → Bool) (l : V × Bool) :
    lit (fun v => !(x v)) l = !(lit x l) := by
  rcases l with ⟨v,_|_⟩ <;> simp [lit]

theorem normalize_nae (g : Formula C V) (v : V) (h : NAE g) :
    ∃ x : V → Bool, x v = false ∧ ∀ c,
      Mixed (lit x (g c 0)) (lit x (g c 1)) (lit x (g c 2)) := by
  obtain ⟨x,hx⟩ := h
  cases hv : x v
  · exact ⟨x,hv,hx⟩
  · refine ⟨fun i => !(x i), by simp [hv], ?_⟩
    intro c
    simp only [lit_flip, mixed_flip]
    exact hx c

theorem split_first (f : Formula C V) (y : V ⊕ Option C → Bool) (c : C) :
    Mixed (lit y (transform f (c,false) 0)) (lit y (transform f (c,false) 1))
      (lit y (transform f (c,false) 2)) ↔
    Mixed (lit (y ∘ Sum.inl) (f c 0)) (lit (y ∘ Sum.inl) (f c 1))
      (y (.inr (some c))) := by
  simp [lit,transform,injectLit]

theorem split_second (f : Formula C V) (y : V ⊕ Option C → Bool) (c : C) :
    Mixed (lit y (transform f (c,true) 0)) (lit y (transform f (c,true) 1))
      (lit y (transform f (c,true) 2)) ↔
    Mixed (!(y (.inr (some c)))) (lit (y ∘ Sum.inl) (f c 2))
      (y (.inr none)) := by
  simp [lit,transform,injectLit]

def privateBit (a c : Bool) := if c then !a else false

theorem split_sound {a b c t : Bool} (h : Mixed a b t) (q : Mixed (!t) c false) :
    a = true ∨ b = true ∨ c = true := by
  cases a <;> cases b <;> cases c <;> cases t <;> simp_all [Mixed]

theorem split_complete {a b c : Bool} (h : a = true ∨ b = true ∨ c = true) :
    Mixed a b (privateBit a c) ∧ Mixed (!(privateBit a c)) c false := by
  cases a <;> cases b <;> cases c <;> simp_all [Mixed,privateBit]

theorem transform_iff (f : Formula C V) : NAE (transform f) ↔ SAT f := by
  rw [sat_three]
  constructor
  · intro h
    obtain ⟨y,hf,hy⟩ := normalize_nae _ (.inr none) h
    refine ⟨y ∘ Sum.inl, fun c => ?_⟩
    have a := (split_first f y c).mp (hy (c,false))
    have b := (split_second f y c).mp (hy (c,true))
    rw [hf] at b
    exact split_sound a b
  · rintro ⟨x,hx⟩
    let y : V ⊕ Option C → Bool
      | .inl v => x v
      | .inr none => false
      | .inr (some c) => privateBit (lit x (f c 0)) (lit x (f c 2))
    refine ⟨y, ?_⟩
    rintro ⟨c,b⟩
    cases b
    · exact (split_first f y c).mpr (split_complete (hx c)).1
    · exact (split_second f y c).mpr (split_complete (hx c)).2

theorem transform_used [Nonempty C] {f : Formula C V} (h : Used f) : Used (transform f) := by
  rintro (v | (_|c))
  · obtain ⟨⟨c,i⟩,h⟩ := h v
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 from by omega) with rfl | rfl | rfl
    · exact ⟨((c,false),0), congrArg Sum.inl h⟩
    · exact ⟨((c,false),1), congrArg Sum.inl h⟩
    · exact ⟨((c,true),1), congrArg Sum.inl h⟩
  · obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨((c,true),2), rfl⟩
  · exact ⟨((c,false),2), rfl⟩

theorem used_bound [Fintype C] [Fintype V] {g : Formula C V} (h : Used g) :
    Fintype.card V ≤ 3 * Fintype.card C := by
  simpa [Fintype.card_prod,Nat.mul_comm] using
    Fintype.card_le_of_surjective (fun o : C × Fin 3 => (g o.1 o.2).1) h

section Numbering

variable [Catalog C] [DecidableEq V]

theorem catalog_length (C : Type) [Catalog C] [Fintype C] :
    (Catalog.ls (A:=C)).length = Fintype.card C := by
  classical
  rw [← List.toFinset_card_of_nodup Catalog.nodup,
    show (Catalog.ls (A:=C)).toFinset = Finset.univ by ext; simp [Catalog.mem]]
  rfl

theorem positions_mem (o : C × Fin 3) : o ∈ positions := by
  cases o
  simp [positions,Catalog.mem]

theorem positions_nodup : (positions (C:=C)).Nodup :=
  Catalog.nodup.product (List.nodup_finRange _)

theorem positions_length [Fintype C] : (positions (C:=C)).length = 3 * Fintype.card C := by
  simp [positions, List.length_product,catalog_length,Nat.mul_comm]

theorem occList_mem (g : Formula C V) (v : V) (o : C × Fin 3) :
    o ∈ occList g v ↔ (g o.1 o.2).1 = v := by
  simp [occList,positions_mem]

theorem occList_nodup (g : Formula C V) (v : V) : (occList g v).Nodup :=
  positions_nodup.filter _

theorem k_le [Fintype C] (g : Formula C V) (v : V) :
    k g v ≤ 3 * Fintype.card C := by
  rw [← positions_length]
  exact List.length_filter_le _ _

theorem k_pos {g : Formula C V} (h : Used g) (v : V) : 0 < k g v := by
  obtain ⟨o,ho⟩ := h v
  exact List.length_pos_of_mem ((occList_mem g v o).mpr ho)

theorem sum_k [Fintype C] [Fintype V] (g : Formula C V) :
    ∑ v, k g v = 3 * Fintype.card C := by
  classical
  have eq : ∀ v, k g v =
      (Finset.univ.filter fun o : C × Fin 3 => (g o.1 o.2).1 = v).card := by
    intro v
    unfold k
    rw [← List.toFinset_card_of_nodup (occList_nodup g v)]
    congr 1
    ext o
    simp [occList_mem]
  simp_rw [eq]
  rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ
    (fun o : C × Fin 3 => (g o.1 o.2).1)]
  simp [Fintype.card_prod,Nat.mul_comm]

variable [DecidableEq C]

theorem rank_lt (g : Formula C V) (o : C × Fin 3) : rank g o < k g (g o.1 o.2).1 :=
  List.idxOf_lt_length_iff.mpr ((occList_mem g _ o).mpr rfl)

theorem rank_inj (g : Formula C V) {o p : C × Fin 3}
    (hv : (g o.1 o.2).1 = (g p.1 p.2).1) (hr : rank g o = rank g p) : o = p := by
  unfold rank at hr
  rw [hv] at hr
  let l := occList g (g p.1 p.2).1
  have ho : @List.idxOf (C × Fin 3) instBEqOfDecidableEq o l < l.length := List.idxOf_lt_length_iff.mpr ((occList_mem _ _ _).mpr hv)
  have hp : @List.idxOf (C × Fin 3) instBEqOfDecidableEq p l < l.length := rank_lt g p
  exact (List.idxOf_get ho).symm.trans
    ((congrArg l.get (Fin.ext hr)).trans (List.idxOf_get hp))

def unrank (g : Formula C V) (v : V) (i : Fin (k g v)) : C × Fin 3 :=
  (occList g v).get i

theorem unrank_spec (g : Formula C V) (v : V) (i : Fin (k g v)) :
    (g (unrank g v i).1 (unrank g v i).2).1 = v ∧ rank g (unrank g v i) = i.val := by
  have hv := (occList_mem g v (unrank g v i)).mp (List.get_mem _ _)
  refine ⟨hv,?_⟩
  rw [rank,hv]
  exact List.get_idxOf (occList_nodup g v) i

end Numbering
end FinalT4
