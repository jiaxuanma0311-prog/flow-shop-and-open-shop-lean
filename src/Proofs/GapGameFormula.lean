import GapGamePresentation

namespace FlowShop.Game.Projection

open Classical Finset
noncomputable section

inductive Formula (V : Type) where
  | input : V → Formula V
  | conj : Formula V → Formula V → Formula V
  | neg : Formula V → Formula V

namespace Formula
variable {V : Type}

def eval (a : V → Bool) : Formula V → Bool
  | input i => a i
  | conj x y => eval a x && eval a y
  | neg x => ! eval a x

def terms : Formula V → Finset (Formula V)
  | input i => {input i}
  | conj x y => insert (conj x y) (terms x ∪ terms y)
  | neg x => insert (neg x) (terms x)

def size : Formula V → ℕ
  | input _ => 1
  | conj x y => size x + size y + 1
  | neg x => size x + 1

theorem term_size (f : Formula V) : f.terms.card ≤ f.size := by
  induction f with
  | input i => simp [terms,size]
  | conj x y a b =>
    rw [terms,size]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_union_le _ _).trans (Nat.add_le_add a b)
  | neg x a =>
    rw [terms,size]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right a _)

theorem root (f : Formula V) : f ∈ f.terms := by cases f <;> simp [terms]

variable (f : Formula V)
abbrev Index := V ⊕ {q // q ∈ f.terms}
def pin (q : Formula V) (hq : q ∈ f.terms) : f.Index := .inr ⟨q,hq⟩

def net : Net f.Index where
  band i j k := ∃ (x y : Formula V) (a : x ∈ f.terms) (b : y ∈ f.terms)
      (c : conj x y ∈ f.terms), i = f.pin x a ∧ j = f.pin y b ∧ k = f.pin (conj x y) c
  bnot i j := ∃ (x : Formula V) (a : x ∈ f.terms) (b : neg x ∈ f.terms),
      i = f.pin x a ∧ j = f.pin (neg x) b
  copy i j := ∃ (x : V) (a : input x ∈ f.terms), i = .inl x ∧ j = f.pin (input x) a
  one _ := False
  zero _ := False

def run (a : V → Bool) : f.Index → Bool := Sum.elim a (fun x => eval a x.val)

theorem realize (a : V → Bool) (sat : eval a f = true) :
    f.net.Accept (f.pin f f.root) (f.run a) := by
  refine ⟨sat,?_,?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro _ _ _ ⟨x,y,u,v,w,rfl,rfl,rfl⟩
    rfl
  · rintro _ _ ⟨x,u,v,rfl,rfl⟩
    rfl
  · rintro _ _ ⟨x,u,rfl,rfl⟩
    rfl

theorem readback (z : f.Index → Bool) (h : f.net.Accept (f.pin f f.root) z) :
    eval (fun i => z (.inl i)) f = true := by
  have run_eq (q : Formula V) (s : q.terms ⊆ f.terms) :
      eval (fun i => z (.inl i)) q = z (f.pin q (s q.root)) := by
    induction q with
    | input i =>
      exact (h.copy _ _ ⟨i,s (input i).root,rfl,rfl⟩).symm
    | conj x y a b =>
      have sx : x.terms ⊆ f.terms :=
        fun _ hi => s (by rw [terms]; exact mem_insert_of_mem (mem_union_left _ hi))
      have sy : y.terms ⊆ f.terms :=
        fun _ hi => s (by rw [terms]; exact mem_insert_of_mem (mem_union_right _ hi))
      rw [eval,a sx,b sy]
      exact (h.band _ _ _ ⟨x,y,sx x.root,sy y.root,s (conj x y).root,rfl,rfl,rfl⟩).symm
    | neg x a =>
      have sx : x.terms ⊆ f.terms :=
        fun _ hi => s (by rw [terms]; exact mem_insert_of_mem hi)
      rw [eval,a sx]
      exact (h.bnot _ _ ⟨x,sx x.root,s (neg x).root,rfl,rfl⟩).symm
  exact (run_eq f (Subset.refl _)).trans h.ok

def check (a : V → Bool) := eval a f

def present : (initial f.check).Presentation f.Index Unit where
  defaultLabel := ⟨fun _ => false⟩
  net _ := f.net
  o := f.pin f f.root
  wires e _ := .inl e
  bits := ⟨fun b _ => b,fun _ _ h => congrFun h ()⟩
  relation x t := by
    constructor
    · rintro ⟨z,h,out⟩
      exact ⟨fun i => z (.inl i),f.readback z h, fun i hi => out i hi⟩
    · rintro ⟨a,h,out⟩
      exact ⟨f.run a,f.realize a h,fun i hi => out i hi⟩

#print axioms present
end Formula

end
end FlowShop.Game.Projection
