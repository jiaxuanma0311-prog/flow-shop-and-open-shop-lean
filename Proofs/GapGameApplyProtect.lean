import GapGameApplyGuard
namespace FlowShop.Game.Projection.Bundle.Apply.Raw
open Classical
noncomputable section
variable {l d : ℕ} {J S K U : Type}
  {input : U ↪ (Fin (d+1) → Bool)} {bits : S ↪ (K → Bool)}
  {g : (J → U) → Option S} (B : Gate l input bits g) (cap : Fin (d+1) → Bool)

def fill (v : Fin l → Bool) : Wires l J d → Bool
  | .inl i => v i
  | .inr (j,.inl i) => !(v (B.read j i))
  | .inr (j,.inr i) => decide (same (v ∘ B.read j) cap i)

theorem construct (validCode : Codes input cap) {v} {row : J → U}
    (h : B.net.Accept B.yes v) (r : ∀ j, v ∘ B.read j = input (row j)) :
    (guard B cap).Accept (pin B.yes) (fill B cap v) := by
  refine ⟨h.ok,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ (⟨i,j,k,e,rfl,rfl,rfl⟩|⟨j,i,rfl,rfl,rfl⟩)
    · exact h.band _ _ _ e
    · apply Bool.eq_iff_iff.mpr
      simp only [pos,fill,decide_eq_true_eq,succ,chooseBit,Bool.and_eq_true,Function.comp_apply]
      cases e : cap i <;> simp [pin,inv,fill]
  · rintro _ _ (⟨i,j,e,rfl,rfl⟩|⟨j,i,rfl,rfl⟩)
    · exact h.bnot _ _ e
    · rfl
  · rintro _ _ (⟨i,j,e,rfl,rfl⟩|⟨j,i,c,rfl,rfl⟩)
    · exact h.copy _ _ e
    · have ok := (validCode _).mp ⟨row j,(r j).symm⟩
      have step : same (v ∘ B.read j) cap i.succ ↔ same (v ∘ B.read j) cap i.castSucc := by
        rw [succ]
        refine and_iff_left_of_imp (fun eq => ?_)
        rw [c]
        exact Bool.eq_false_iff.mpr (fun e => by have := ok i eq e; simp [c] at this)
      simp only [pos,fill,step]
  · rintro _ (⟨i,e,rfl⟩|⟨j,rfl⟩)
    · exact h.one _ e
    · simp [pos,fill]
  · rintro _ ⟨i,e,rfl⟩
    exact h.zero _ e

variable [Fintype J]
def rename {I X : Type} (f : I ≃ X) (N : Net I) : Net X where
  band i j k := N.band (f.symm i) (f.symm j) (f.symm k)
  bnot i j := N.bnot (f.symm i) (f.symm j)
  copy i j := N.copy (f.symm i) (f.symm j)
  one i := N.one (f.symm i)
  zero i := N.zero (f.symm i)

theorem renamed {I X : Type} (f : I ≃ X) (N : Net I) (o : I) (w : X → Bool) :
    (rename f N).Accept (f o) w ↔ N.Accept o (w ∘ f) := by
  constructor
  · intro h
    refine ⟨h.ok,?_,?_,?_,?_,?_⟩
    · exact fun i j k e => h.band (f i) (f j) (f k) (by simpa [rename] using e)
    · exact fun i j e => h.bnot (f i) (f j) (by simpa [rename] using e)
    · exact fun i j e => h.copy (f i) (f j) (by simpa [rename] using e)
    · exact fun i e => h.one (f i) (by simpa [rename] using e)
    · exact fun i e => h.zero (f i) (by simpa [rename] using e)
  · intro h
    exact ⟨h.ok, fun i j k e => by simpa using h.band _ _ _ e,
      fun i j e => by simpa using h.bnot _ _ e,
      fun i j e => by simpa using h.copy _ _ e,
      fun i e => by simpa using h.one _ e, fun i e => by simpa using h.zero _ e⟩

include B in
theorem protect (validCode : Codes input cap) :
    Nonempty (Chip (Fintype.card (Wires l J d)) input bits g) := by
  let f := Fintype.equivFin (Wires l J d)
  refine ⟨{ net := rename f (guard B cap), yes := f (pin B.yes)
            read := fun j => f ∘ pin ∘ B.read j
            write := f ∘ pin ∘ B.write
            sound := ?_, complete := ?_ }⟩
  · intro z h
    exact extract B cap validCode ((renamed f _ _ z).mp h)
  · intro row s hs
    obtain ⟨v,h,w,r⟩ := B.complete row s hs
    let z := fill B cap v ∘ f.symm
    have e : z ∘ f = fill B cap v := by ext; simp [z]
    refine ⟨z,(renamed f _ _ z).mpr (e.symm ▸ construct B cap validCode h r),?_,?_⟩
    · change (z ∘ f) ∘ pin ∘ B.write = _
      rw [e]; exact w
    · intro j
      change (z ∘ f) ∘ pin ∘ B.read j = _
      rw [e]; exact r j

#print axioms protect
end
end FlowShop.Game.Projection.Bundle.Apply.Raw

