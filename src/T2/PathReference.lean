import T2.PathBranch

namespace FinalT2.Path.Reference
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint Finset Real
noncomputable section
variable {T : ℕ}

def stop (A : Finset (ℕ × ℕ)) (v : Node) : Reader T := fun n t =>
  if v.zeros = 0 then (draw (Fin (2^v.depth))).map (fun i =>
    let x := v.base+i.val
    let b := Greedy.step A x t
    ⟨b,(n:ℝ)+1,[⟨x,t,b⟩]⟩)
  else Law.pt ⟨t,(n:ℝ)+1,[]⟩

def overflow (P j n : ℕ) :=
  decide (P*((2^24+1)^j)^denominator < ((n+1)*(2^24)^j)^denominator)

/-- The label parameter n stands for n+1. Traversing the children
decreases fuel and advances the block phase. -/
def read (A : Finset (ℕ × ℕ)) (P : ℕ) (c : Parameters) :
    ℕ → ℕ → Node → Reader T
  | 0,_,v => stop A v
  | d+1,z,v =>
    if v.stop then stop A v else
      let raw := split (v.zeros-1) (read A P c d (z+1) v.l) (read A P c d (z+1) v.r)
      if z % g P = 0 then fun n t => correct c t (overflow P v.zeros n) (raw n t)
      else raw

def Valid (A : Finset (ℕ × ℕ)) (p : Reader T) :=
  ∀ n t, Trace.ValidLaw (Greedy.step A) t (p n t) ∧
      ∀ i, ((p n t).read i).gross = n+1

theorem stop_valid (A : Finset (ℕ × ℕ)) (v : Node) : Valid (T:=T) A (stop A v) := by
  intro n t
  let check (p : Law (Story T)) := Trace.ValidLaw (Greedy.step A) t p ∧
    ∀ i, (p.read i).gross = n+1
  change check (stop A v n t)
  rw [stop]
  split
  · constructor
    · intro i
      refine ⟨Greedy.advances A _ t,?_,?_,?_⟩
      · simp [Law.map,Trace.size]
      · simp [Law.map]
      · simp [Law.map,Trace.count,Trace.occ]
    · intro i; rfl
  · constructor
    · intro i
      refine ⟨le_rfl,?_,?_,?_⟩
      · simp [Trace.size,Law.pt];positivity
      · simp [Law.pt]
      · simp [Law.pt,Trace.count,Trace.cover];intro j;split <;> first | rfl | omega
    · intro i; rfl

theorem split_valid {A : Finset (ℕ × ℕ)} (j : ℕ) {L R : Reader T}
    (lh : Valid A L) (rh : Valid A R) : Valid A (split j L R) := by
  intro n t
  constructor
  · rintro ⟨(_|_|i),h⟩
    · exact (lh n t).1 h
    · exact (rh n t).1 h
    · exact ((lh i.val t).1 h.1).appended ((rh (n-1-i.val) _).1 h.2)
  · rintro ⟨(_|_|i),h⟩
    · exact (lh n t).2 h
    · exact (rh n t).2 h
    · change ((L i.val t).read h.1).gross +
          ((R (n-1-i.val) ((L i.val t).read h.1).out).read h.2).gross = _
      rw [(lh i.val t).2,(rh _ _).2]
      have e : (i.val:ℝ)+ (n-1-i.val:ℕ)+1 = n := by
        exact_mod_cast (show i.val + (n-1-i.val)+1=n by omega)
      linarith

theorem correct_gross (c : Parameters) (t : Clock T) (b : Bool) (p : Law (Story T))
    (z : ℝ) (h : ∀ i, (p.read i).gross = z) :
    ∀ i, ((correct c t b p).read i).gross = z := by
  cases b
  · rintro ⟨⟨i,r⟩,u⟩; cases u <;> exact h i
  · rintro ⟨i,r⟩; exact h i

theorem read_valid (A : Finset (ℕ × ℕ)) (P : ℕ) (c : Parameters) (d z : ℕ) (v : Node) :
    Valid (T:=T) A (read A P c d z v) := by
  induction d generalizing z v with
  | zero => exact stop_valid A v
  | succ d ih =>
    rw [read]
    split
    · exact stop_valid A v
    · have ok := split_valid (v.zeros-1) (ih (z+1) v.l) (ih (z+1) v.r)
      simp only
      split
      · intro n t
        refine ⟨correct_good c _ _ (ok n t).1,?_⟩
        exact correct_gross _ _ _ _ _ (ok n t).2
      · exact ok

theorem input_cover {P j n m : ℕ} (h : n+1 ≤ m) (ok : overflow P j n = false) :
    n+1 ≤ capInput P j m := by
  unfold overflow at ok
  apply Nat.le_findGreatest h
  exact le_of_not_gt (of_decide_eq_false ok)

#print axioms read_valid
#print axioms input_cover
end
end FinalT2.Path.Reference

