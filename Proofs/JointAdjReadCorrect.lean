import JointAdjRead
namespace SharpFlow.Advice.Eliminate.Wiring.Ordered
set_option maxHeartbeats 320000
set_option maxRecDepth 2800

namespace Access
variable (A : Access) {i : ℕ}

theorem gate_at (hi : i < A.size.1) :
    A.read.1.gate i = encode (A.kind i).1.1 (pair (A.incoming A.size.1 i).1) := by
  simp [read,lookup,List.getElem?_range,hi,fetch]

theorem chosen (legal : A.Legal) : A.output A.read.1.out := by
  let marks := ((List.range A.size.1).map (A.fetch A.size.1)).filterMap Row.mark
  have mem (j : ℕ) : j ∈ marks ↔ A.output j := by
    constructor
    · intro h
      obtain ⟨r,hr,rj⟩ := List.mem_filterMap.mp h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
      dsimp only [fetch] at rj
      split at rj
      · rename_i ok
        have e := Option.some.inj rj
        subst j
        exact ⟨List.mem_range.mp hk,ok⟩
      · contradiction
    · intro h
      refine List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr h.1,rfl⟩,?_⟩
      simp only [fetch,h.2,↓reduceIte]
  obtain ⟨j,hj,_⟩ := legal.1
  have present := (mem j).mpr hj
  change A.output (marks.head?.getD 0)
  apply (mem _).mp
  cases eq : marks with
  | nil => rw [eq] at present; contradiction
  | cons => simp

theorem pair_ok (xs : List ℕ) (distinct : xs.Nodup) (some : ∃ j, j ∈ xs)
    (few : ∀ a b c, a ∈ xs → b ∈ xs → c ∈ xs → a=b ∨ a=c ∨ b=c) :
    ∀ j, j ∈ xs ↔ j = (pair xs).1 ∨ j = (pair xs).2 := by
  cases xs with
  | nil => simp at some
  | cons a tail =>
    cases tail with
    | nil => simp [pair]
    | cons b rest =>
      have h : a ≠ b := fun e => (List.nodup_cons.mp distinct).1 (by simp [e])
      intro j
      constructor
      · intro hj
        rcases few a b j (by simp) (by simp) hj with e|e|e
        · exact (h e).elim
        · exact Or.inl e.symm
        · exact Or.inr e.symm
      · simp [pair]; tauto

theorem selected (legal : A.Legal) (hi : i < A.size.1)
    {op : Op} (eq : (A.kind i).1.1 = .inr op) :
    let ab := pair (A.incoming A.size.1 i).1
    ∀ j, A.pred i j ↔ j = ab.1 ∨ j = ab.2 := by
  let xs := (A.incoming A.size.1 i).1
  have mem (j : ℕ) : j ∈ xs ↔ A.pred i j := by
    simp only [xs,incoming,collect_eq,List.mem_filter,List.mem_range,pred]
  have nodup : xs.Nodup := by
    simp only [xs,incoming,collect_eq]
    exact List.nodup_range.filter _
  have g := legal.2 i hi
  rw [eq] at g
  obtain ⟨⟨a,ha⟩,count,_⟩ := g
  have c := pair_ok xs nodup ⟨a,(mem a).mpr ha⟩ (fun x y z hx hy hz =>
    count x y z ((mem x).mp hx) ((mem y).mp hy) ((mem z).mp hz))
  exact fun j => (mem j).symm.trans (c j)

theorem valid (h : A.Valid) : A.read.1.Valid := by
  obtain ⟨height,bound,inc⟩ := h.2
  refine ⟨(A.chosen h.1).1,height,fun j hj => ⟨bound _ hj,?_⟩⟩
  intro op a b gate
  have small : j < A.size.1 := hj
  rw [gate_at A small] at gate
  cases eq : (A.kind j).1.1 with
  | inl x => rw [eq,encode] at gate; contradiction
  | inr kind =>
    rw [eq,encode] at gate
    obtain ⟨_,same⟩ := Prod.mk.inj (Sum.inr.inj gate)
    have pr := selected A h.1 small eq
    dsimp only at pr
    rw [same] at pr
    have ha := (pr a).mpr (Or.inl rfl)
    have hb := (pr b).mpr (Or.inr rfl)
    exact ⟨ha.1,hb.1,inc a j ha.1 small ha.2,inc b j hb.1 small hb.2⟩

theorem solution (h : A.Valid) {x : Bits} {y : Bool} (sat : A.Solution x y) :
    A.read.1.Solution x y := by
  obtain ⟨v,out,t⟩ := sat
  refine ⟨v,out _ (A.chosen h.1),?_⟩
  intro j hj
  have small : j < A.size.1 := hj
  have g := t j small
  rw [gate_at A small]
  cases eq : (A.kind j).1.1 with
  | inl k => rw [eq] at g;exact g
  | inr op =>
    have pr := selected A h.1 small eq
    let ab := pair (A.incoming A.size.1 j).1
    have ha : A.pred j ab.1 := (pr _).mpr (Or.inl rfl)
    have hb : A.pred j ab.2 := (pr _).mpr (Or.inr rfl)
    rw [eq] at g
    cases op with
    | inv => exact g _ ha
    | both =>
      change v j = (v ab.1 && v ab.2)
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true]
      refine g.trans ⟨fun z => ⟨z _ ha,z _ hb⟩,?_⟩
      intro z k hk
      rcases (pr k).mp hk with rfl|rfl
      · exact z.1
      · exact z.2
    | either =>
      change v j = (v ab.1 || v ab.2)
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true]
      refine g.trans ⟨?_,?_⟩
      · rintro ⟨k,hk,ok⟩
        rcases (pr k).mp hk with rfl|rfl
        · exact Or.inl ok
        · exact Or.inr ok
      · rintro (a|b)
        · exact ⟨_,ha,a⟩
        · exact ⟨_,hb,b⟩

#print axioms valid
#print axioms solution
#print axioms cost

end Access
end SharpFlow.Advice.Eliminate.Wiring.Ordered
