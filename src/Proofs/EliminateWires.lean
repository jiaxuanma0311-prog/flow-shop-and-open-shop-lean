import EliminateDirectTrace
namespace SharpFlow.Advice.Eliminate.Sampling.Build
open scoped Classical
noncomputable section
variable {R : Type} {p q : Set (R → Bool)} {n m : ℕ}

/-- A circuit has to work on all valid input pairs simultaneously.
A context records signals already wired in, so sharing is charged once. -/
def Ready {X : Type} (p : Set (R → Bool)) (e : R → X → Bool) :=
  ∀ f ∈ p, ∃ j, ∀ r, e r j = f r

def Can (p : Set (R → Bool)) (n : ℕ) (f : R → Bool) : Prop :=
  ∀ ⦃X : Type⦄ (e : R → X → Bool), Ready p e →
    ∃ c : Net X, c.size ≤ n ∧ ∀ r, c.run (e r) = f r

def Fixed (p : Set (R → Bool)) := ∀ b : Bool, (fun _ : R => b) ∈ p
theorem Fixed.weaken (h : Fixed p) (u : p ⊆ q) : Fixed q := fun b => u (h b)
variable {f g : R → Bool}

theorem free (h : f ∈ p) : Can p 0 f := by
  intro X e he
  obtain ⟨j,hj⟩ := he _ h
  exact ⟨.ret j,Nat.le_refl _,hj⟩

theorem Can.up (h : Can p n f) (u : n ≤ m) : Can p m f := by
  intro X e he
  obtain ⟨c,ch,cc⟩ := h e he
  exact ⟨c,ch.trans u,cc⟩

theorem Can.weaken (h : Can p n f) (u : p ⊆ q) : Can q n f :=
  fun _ e he => h e (fun _ hj => he _ (u hj))

theorem Can.eq (h : Can p n f) (u : ∀ r, f r = g r) : Can p n g := by
  rwa [← funext u]

theorem Can.neg (h : Can p n f) : Can p (n+1) (fun r => !(f r)) := by
  intro X e he
  obtain ⟨c,ch,cc⟩ := h e he
  exact ⟨c.neg,by simp [ch],fun r => by simp [cc]⟩

theorem Can.conj (h : Can p n f) (j : Can p m g) :
    Can p (n+m+2) (fun r => f r && g r) := by
  intro X e he
  obtain ⟨c,ch,cc⟩ := h e he
  obtain ⟨d,dh,dd⟩ := j e he
  exact ⟨c.conj d,by rw [Net.size_conj];omega,fun r => by simp [cc,dd]⟩

theorem Can.disj (h : Can p n f) (j : Can p m g) :
    Can p (n+m+3) (fun r => f r || g r) := by
  intro X e he
  obtain ⟨c,ch,cc⟩ := h e he
  obtain ⟨d,dh,dd⟩ := j e he
  exact ⟨c.disj d,by rw [Net.size_disj];omega,fun r => by simp [cc,dd]⟩

theorem Can.share (h : Can p n f)
    (j : ∀ q ⊇ p, f ∈ q → Can q m g) : Can p (n+m) g := by
  intro X e he
  obtain ⟨c,ch,cc⟩ := h e he
  let e' := fun r => push (c.run (e r)) (e r)
  have he' : Ready (insert f p) e' := by
    rintro k (rfl|hk)
    · exact ⟨none,cc⟩
    · obtain ⟨i,hi⟩ := he _ hk
      exact ⟨some i,hi⟩
  obtain ⟨d,dh,dd⟩ := j _ (Set.subset_insert _ _) (Set.mem_insert _ _) e' he'
  exact ⟨c.bind d,by rw [Net.size_bind];omega,fun r => by rw [Net.run_bind];exact dd r⟩

theorem shareSet {I : Type} {a : I → R → Bool} (s : Finset I)
    (h : ∀ i ∈ s, Can p n (a i))
    (j : ∀ q ⊇ p, (∀ i ∈ s, a i ∈ q) → Can q m g) :
    Can p (s.card*n+m) g := by
  induction s using Finset.induction_on generalizing p with
  | empty => simpa using j p (by rfl) (by simp)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Nat.succ_mul,add_right_comm,add_comm _ n]
    apply (h i (by simp)).share
    intro q pq iq
    apply ih (fun k hk => (h k (by simp [hk])).weaken pq)
    intro u qu hu
    apply j u (pq.trans qu)
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hs
    · exact qu iq
    · exact hu _ hs

theorem shareAll {I : Type} [Fintype I] {a : I → R → Bool}
    (h : ∀ i, Can p n (a i))
    (j : ∀ q ⊇ p, (∀ i, a i ∈ q) → Can q m g) :
    Can p (Fintype.card I*n+m) g :=
  shareSet Finset.univ (fun i _ => h i) (fun q pq hq => j q pq (fun i => hq i (by simp)))

theorem existsSet {I : Type} (P : I → R → Prop) (s : Finset I) (hp : Fixed p)
    (h : ∀ i, Can p n (fun r => decide (P i r))) :
    Can p (s.card*(n+3)) (fun r => decide (∃ i ∈ s, P i r)) := by
  induction s using Finset.induction_on with
  | empty =>
    apply (free (hp false)).up (Nat.zero_le _) |>.eq
    simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Nat.succ_mul]
    apply ((h i).disj ih).up (by omega) |>.eq
    intro r
    apply Bool.eq_iff_iff.mpr
    simp

theorem existsAll {I : Type} [Fintype I] (P : I → R → Prop) (hp : Fixed p)
    (h : ∀ i, Can p n (fun r => decide (P i r))) :
    Can p (Fintype.card I*(n+3)) (fun r => decide (∃ i, P i r)) := by
  apply (existsSet P Finset.univ hp h).eq
  intro r
  apply Bool.eq_iff_iff.mpr
  simp


end
end SharpFlow.Advice.Eliminate.Sampling.Build
