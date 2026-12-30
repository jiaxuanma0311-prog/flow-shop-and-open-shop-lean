import PaperLink.Rank
import ShopModel.Job

namespace PaperLink.JobShop
open JS.Route

variable {J T : Type} [Fintype J] {q D A g R m : ℕ} (X : System J T D A g q m)

abbrev Visit (J : Type) (D A g q R m : ℕ) := J × Block D A g q R × Bool × Fin m

/-- Keep both laps. Repeated visits on one machine stay distinct operations. -/
noncomputable def routed (R : ℕ) :
    ShopModel.Routed (Fintype.card J) m (Visit J D A g q R m) where
  owner x := Fintype.equivFin J x.1
  machine x := x.2.2.2
  pos x := orderPos X x.1 x.2.1 x.2.2.1 x.2.2.2
  time x := dur X x.1 x.2.1 x.2.2.1 x.2.2.2
  unique := by
    rintro ⟨j,u,b,i⟩ ⟨k,v,d,l⟩ hj eq
    change Fintype.equivFin J j = Fintype.equivFin J k at hj
    obtain rfl := (Fintype.equivFin J).injective hj
    change orderPos X j u b i = orderPos X j v d l at eq
    obtain ⟨rfl,rfl,rfl⟩ := orderPos_inj X j u v b d i l eq
    rfl

def flatten (s : Starts ℝ J D A g q R m) (x : Visit J D A g q R m) :=
  s x.1 x.2.1 x.2.2.1 x.2.2.2

theorem schedule_iff (s : Starts ℝ J D A g q R m) (C : ℝ)
    (hr : 0 < R) (hc : 0 ≤ C) :
    Schedule X s C ↔
    ShopModel.Feasible (routed X R).time (routed X R).before
      (routed X R).conflict (flatten s) C := by
  have pos (x : Visit J D A g q R m) : 0 < (routed X R).time x := by
    change 0 < dur X x.1 x.2.1 x.2.2.1 x.2.2.2
    unfold dur
    split
    · exact Nat.pow_pos hr
    exact Nat.zero_lt_one
  constructor
  · intro hs
    have chain : ∀ x y, (routed X R).before x y →
        flatten s x + (routed X R).time x ≤ flatten s y := by
      rintro ⟨j,u,b,i⟩ ⟨k,v,d,l⟩ ⟨hj,ho⟩
      change Fintype.equivFin J j = Fintype.equivFin J k at hj
      obtain rfl := (Fintype.equivFin J).injective hj
      change orderPos X j u b i < orderPos X j v d l at ho
      exact hs.chain j u v b d i l ((orderPos_lt X j u v b d i l).mp ho)
    refine ⟨hc, fun x => ⟨hs.nn _ _ _ _,hs.done _ _ _ _⟩,chain,?_⟩
    intro x y h _ _
    by_cases he : (routed X R).owner x = (routed X R).owner y
    · have ne : (routed X R).pos x ≠ (routed X R).pos y :=
        fun eq => h.1 ((routed X R).unique x y he eq)
      exact (lt_or_gt_of_ne ne).imp (fun lt => chain _ _ ⟨he,lt⟩)
        (fun gt => chain _ _ ⟨he.symm,gt⟩)
    obtain ⟨j,u,b,i⟩ := x
    obtain ⟨k,v,d,l⟩ := y
    have hil : i = l := h.2.resolve_right he
    subst l
    have hne : j ≠ k := fun eq => he (congrArg (Fintype.equivFin J) eq)
    exact hs.disjoint j k u v b d i hne
  · intro h
    refine ⟨fun j u b i => (h.times (j,u,b,i)).1,
      fun j u b i => (h.times (j,u,b,i)).2, ?_, ?_⟩
    · intro j u v b d i l ho
      exact h.route (j,u,b,i) (j,v,d,l) ⟨rfl,(orderPos_lt X j u v b d i l).mpr ho⟩
    · intro j k u v b d i hne
      have e : (routed X R).conflict (j,u,b,i) (k,v,d,i) :=
        ⟨fun eq => hne (congrArg Prod.fst eq),.inl rfl⟩
      exact h.separated _ _ e (pos _) (pos _)

theorem deadline_iff (C : ℝ) (hr : 0 < R) (hc : 0 ≤ C) :
    (∃ s : Starts ℝ J D A g q R m, Schedule X s C) ↔
    ShopModel.Achievable (routed X R).time (routed X R).before (routed X R).conflict C := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨flatten s,(schedule_iff X s C hr hc).mp hs⟩
  · rintro ⟨s,hs⟩
    let t : Starts ℝ J D A g q R m := fun j u b i => s (j,u,b,i)
    exact ⟨t,(schedule_iff X t C hr hc).mpr hs⟩

end PaperLink.JobShop
