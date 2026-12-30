import SearchPolyCNFSource

namespace SharpFlow.Advice.Eliminate.SearchPoly.CNF

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers Sampling.Flexible
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

/-- Only raw finite variable slots and gate names are ever needed by
the clause writer. A `none` created by a NAND binder is always legal. -/
def safe : {α : Type} → (α → Prop) → Net α → Prop
  | _, p, .ret x => p x
  | _, p, .gate a b t => p a ∧ p b ∧ safe (push True p) t

variable {α β : Type} {p : α → Prop} {q : β → Prop}

theorem safe_rename (g : Net α) (h : safe p g) (f : α → β) (hf : ∀ x, p x → q (f x)) :
    safe q (g.rename f) := by
  induction g generalizing β with
  | ret x => exact hf x h
  | gate x y t ih =>
    rw [safe] at h
    rw [Net.rename,safe]
    refine ⟨hf x h.1,hf y h.2.1,ih h.2.2 (Option.map f) ?_⟩
    rintro (_ | x)
    · exact id
    · exact hf x

theorem safe_bind (g : Net α) (h : safe p g) (d : Net (Option α)) (hd : safe (push True p) d) :
    safe p (g.bind d) := by
  induction g with
  | ret x =>
    rw [Net.bind]
    apply safe_rename _ hd
    rintro (_ | y)
    · exact fun _ => h
    · exact id
  | gate x y t ih =>
    rw [safe] at h
    rw [Net.bind,safe]
    refine ⟨h.1,h.2.1,ih h.2.2 _ (safe_rename _ hd _ ?_)⟩
    rintro (_ | z) <;> exact id

variable {g d : Net α}
theorem safe_neg (h : safe p g) : safe p g.neg :=
  safe_bind _ h _ ⟨trivial,trivial,trivial⟩

theorem safe_join (h : safe p g) (v : safe p d) : safe p (g.join d) :=
  safe_bind _ h _ (safe_bind _ (safe_rename _ v some (fun _ a => a)) _ ⟨trivial,trivial,trivial⟩)

theorem safe_and (h : safe p g) (v : safe p d) : safe p (g.conj d) :=
  safe_neg (safe_join h v)

theorem safe_or (h : safe p g) (v : safe p d) : safe p (g.disj d) :=
  safe_join (safe_neg h) (safe_neg v)

def narrow (m : ℕ) : Port → Prop
  | .lit _ => True
  | .key _ => False
  | .bit i => i < m

theorem safe_literal {m : ℕ} (t : Literal m) : safe (narrow m) (literal t) := by
  have h : safe (narrow m) (Net.ret (Port.bit t.1.val)) := t.1.isLt
  simp only [literal]
  split
  · exact safe_neg h
  · exact h

theorem safe_written (xs : List Clause) (i : ℕ) :
    safe (narrow (vars xs)) (partialWrite xs i).out := by
  suffices ∀ js, safe (narrow (vars xs)) (Work.writeClauses (a xs) (b xs) (c xs) js).out
    from this _
  intro js
  induction js with
  | nil => exact trivial
  | cons j js ih =>
    exact safe_and (safe_or (safe_literal _) (safe_or (safe_literal _) (safe_literal _))) ih

end SharpFlow.Advice.Eliminate.SearchPoly.CNF
