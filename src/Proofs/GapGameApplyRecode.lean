import GapGameApplyCodes
namespace FlowShop.Game.Projection.Bundle.Apply.Raw
open Classical
noncomputable section
namespace Recode
variable {l c d : ℕ} {J S K U : Type} {input : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)} {g : (J → U) → Option S}

/-- Output transducer. Compute all equalities with the possible
    output codes one bit at a time, and copy the selected entry. -/
abbrev Tape (l c : ℕ) (S K : Type) :=
  Fin l ⊕ Option K ⊕ Fin (c+1) ⊕ S × Fin (c+2)

def old (i : Fin l) : Tape l c S K := .inl i
def nil : Tape l c S K := .inr (.inl none)
def answer (k : K) : Tape l c S K := .inr (.inl (some k))
def reverse (i : Fin (c+1)) : Tape l c S K := .inr (.inr (.inl i))
def equal (s : S) (i : Fin (c+2)) : Tape l c S K := .inr (.inr (.inr (s,i)))

variable (bits : S ↪ (K → Bool)) (B : Gate l input code g)

def selected (s : S) (i : Fin (c+1)) : Tape l c S K :=
  if code s i then old (B.write i) else reverse i

def net : Net (Tape l c S K) where
  band x y z := (∃ i j k, B.net.band i j k ∧ x = old i ∧ y = old j ∧ z = old k) ∨
    (∃ (s : S) (i : Fin (c+1)), x = equal s i.castSucc ∧
      y = selected (K:=K) B s i ∧ z = equal s i.succ) ∨
    ∃ s k, x = equal s (Fin.last _) ∧ y = answer k ∧
      z = (if bits s k then equal s (Fin.last _) else nil)
  bnot x y := (∃ i j, B.net.bnot i j ∧ x = old i ∧ y = old j) ∨
    ∃ i, x = old (B.write i) ∧ y = reverse i
  copy x y := ∃ i j, B.net.copy i j ∧ x = old i ∧ y = old j
  one x := (∃ i, B.net.one i ∧ x = old i) ∨ ∃ s, x = equal s 0
  zero x := (∃ i, B.net.zero i ∧ x = old i) ∨ x = nil

theorem selected_read {z} (h : (net bits B).Accept (old B.yes) z)
    (s : S) (i : Fin (c+1)) :
    z (selected B s i) = true ↔ z (old (B.write i)) = code s i := by
  have neg := h.bnot _ _ (.inr ⟨i,rfl,rfl⟩)
  cases e : code s i <;> simp [selected,e,neg]

theorem equal_read {z} (h : (net bits B).Accept (old B.yes) z)
    (s : S) (i : Fin (c+2)) :
    z (equal s i) = true ↔ same (z ∘ old ∘ B.write) (code s) i := by
  induction i using Fin.induction with
  | zero => simp [h.one _ (.inr ⟨s,rfl⟩)]
  | succ i ih =>
    rw [succ,h.band _ _ _ (.inr (.inl ⟨s,i,rfl,rfl,rfl⟩)),Bool.and_eq_true,ih,
      selected_read bits B h]
    rfl

theorem last_iff (x y : Fin (c+1) → Bool) : same x y (Fin.last _) ↔ x = y := by
  exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => congrFun h i⟩

theorem read {z} (h : (net bits B).Accept (old B.yes) z)
    {s : S} (e : z ∘ old ∘ B.write = code s) : z ∘ answer = bits s := by
  have eq := (equal_read bits B h s (Fin.last _)).mpr ((last_iff _ _).mpr e)
  have clear := h.zero _ (.inr rfl)
  funext k
  have m := h.band _ _ _ (.inr (.inr ⟨s,k,rfl,rfl,rfl⟩))
  cases b : bits s k <;> simp [eq,b,clear] at m <;> exact m

def fill (w : Fin l → Bool) (t : S) : Tape l c S K → Bool
  | .inl i => w i
  | .inr (.inl none) => false
  | .inr (.inl (some k)) => bits t k
  | .inr (.inr (.inl i)) => !(w (B.write i))
  | .inr (.inr (.inr (s,i))) => decide (same (w ∘ B.write) (code s) i)

theorem supply {w} {t : S} (h : B.net.Accept B.yes w)
    (e : w ∘ B.write = code t) :
    (net bits B).Accept (old B.yes) (fill bits B w t) := by
  refine ⟨h.ok,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ (⟨i,j,k,a,rfl,rfl,rfl⟩|⟨s,i,rfl,rfl,rfl⟩|⟨s,k,rfl,rfl,rfl⟩)
    · exact h.band _ _ _ a
    · apply Bool.eq_iff_iff.mpr
      simp only [equal,fill,decide_eq_true_eq,succ,selected,Bool.and_eq_true,Function.comp_apply]
      cases a : code s i <;> simp [old,reverse,fill]
    · by_cases r : t = s
      · subst t
        cases a : bits s k <;> simp [a,equal,nil,answer,fill,last_iff,e]
      · have ne : code t ≠ code s := code.injective.ne r
        cases a : bits s k <;> simp [a,equal,nil,answer,fill,last_iff,e,ne]
  · rintro _ _ (⟨i,j,a,rfl,rfl⟩|⟨i,rfl,rfl⟩)
    · exact h.bnot _ _ a
    · rfl
  · rintro _ _ ⟨i,j,a,rfl,rfl⟩
    exact h.copy _ _ a
  · rintro _ (⟨i,a,rfl⟩|⟨s,rfl⟩)
    · exact h.one _ a
    · simp [equal,fill]
  · rintro _ (⟨i,a,rfl⟩|rfl)
    · exact h.zero _ a
    · rfl

#print axioms read
#print axioms supply
end Recode
end
end FlowShop.Game.Projection.Bundle.Apply.Raw

