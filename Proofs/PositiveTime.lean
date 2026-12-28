import Time
import PositiveBridge

namespace FlowPositive.Timing
open FlowShop.Time FlowShop.OpenShop.Global FlowPositive.Bridge
variable {T α : Type} [LE T] {m W D : Nat} (C : Clock T)

/-- An arbitrary number of jobs and only consecutive precedences.
The deadline is the integer W*D from the reduction. -/
structure Raw (α : Type) (m W D : Nat) where
  start : α → Nat → T
  proc : α → Nat → Nat
  base : ∀ j i, i < m → C.tick 0 ≤ start j i
  pos : ∀ j i, i < m → 1 ≤ proc j i
  next : ∀ j i, i+1 < m → C.add (start j i) (proc j i) ≤ start j (i+1)
  mutex : ∀ i, i < m → ∀ j k, j ≠ k →
    C.add (start j i) (proc j i) ≤ start k i ∨ C.add (start k i) (proc k i) ≤ start j i
  finish : ∀ j i, i < m → C.add (start j i) (proc j i) ≤ C.tick (W*D)

theorem integral (S : Raw C α m W D) :
    ∃ I : Schedule α m W D, I.proc = S.proc ∧
    ∀ j i, i < m → C.tick (I.start j i) ≤ S.start j i := by
  let B := fun j i k => (i < m → C.tick k ≤ S.start j i)
  let cuts := fun j i => greatest_cut (B j i) (S.base j i) (W*D)
  let u := fun j i => Classical.choose (cuts j i)
  have ok : ∀ j i, B j i (u j i) ∧ u j i ≤ W*D ∧
      ∀ k, k ≤ W*D → B j i k → k ≤ u j i :=
    fun j i => Classical.choose_spec (cuts j i)
  have endpt : ∀ j i, i < m →
      C.tick (u j i + S.proc j i) ≤ C.add (S.start j i) (S.proc j i) :=
    fun j i hi => C.advance ((ok j i).1 hi)
  have cap : ∀ j i, i < m → u j i + S.proc j i ≤ W*D :=
    fun j i hi => (C.embed _ _).1 (C.trans (endpt j i hi) (S.finish j i hi))
  have order : ∀ j i k l, i < m →
      C.add (S.start j i) (S.proc j i) ≤ S.start k l → u j i + S.proc j i ≤ u k l :=
    fun j i k l hi h => (ok k l).2.2 _ (cap j i hi) (fun _ => C.trans (endpt j i hi) h)
  refine ⟨⟨u, S.proc, S.pos, ?_, ?_, cap⟩,rfl,fun j i => (ok j i).1⟩
  · intro j i hi
    exact order j i j (i+1) (by omega) (S.next j i hi)
  · intro i hi j k ne
    exact (S.mutex i hi j k ne).imp (order j i k i hi) (order k i j i hi)

/-- If a demand always follows the selected levels, and each selection
can be realized by some enumerated job, a short schedule is impossible.
The hypotheses explicitly expose layout and demand coverage. -/
theorem exclude {β : Type} {ℓ R d : Nat} (hw : 0 < W) (pos : 0 < ℓ)
    (S : Raw C α m W (ℓ*d))
    (witness : ∀ I : Schedule α m W (ℓ*d), I.proc = S.proc →
      ∃ (last : Nat → β → Nat) (plans : Nat → β → List (Plan α)),
        (∀ k, k < ℓ → ∀ v, Layout I R (last k v) (plans k v)) ∧
        (∀ k, k < ℓ → ∀ v, 3*d < 2*((plans k v).length*R)) ∧
        (∀ b : Nat → β → Level,
          (∀ k, k < ℓ → ∀ v, b k v ∈ (plans k v).map (level I (last k v))) →
          ∃ vs : List β, vs.length = ℓ ∧ ∃ j, Traverses I j (selected b 0 vs) 0)) :
    False := by
  obtain ⟨I,h,_⟩ := integral C S
  obtain ⟨last,plans,layout,size,hit⟩ := witness I h
  obtain ⟨b,mem,never⟩ := designation_from_schedule I hw pos last plans layout size
  obtain ⟨vs,len,j,pass⟩ := hit b mem
  exact never vs len j pass

end FlowPositive.Timing
