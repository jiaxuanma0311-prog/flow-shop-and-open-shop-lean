import JobShop.PublicOrder

/-! Adjacent route constraints on a public table are equivalent to the
    full chain constraints of the constructed job shop. -/

namespace JS.Public
noncomputable section
open JS.BoolSys
variable {m : ℕ} {α : Type} [Semiring α] [PartialOrder α]

namespace Flat
variable (X : Flat m)
abbrev Starts (α : Type) := Fin X.n → Op X.k m → α
def length (j : Fin X.n) (o : Op X.k m) : ℕ := X.time j o.1 o.2.1 o.2.2

/-- Immediate successors suffice, including transitions across lap and block boundaries. -/
structure Schedule (S : X.Starts α) (C : α) : Prop where
  nn : ∀ j u, 0 ≤ S j u
  done : ∀ j u, S j u + ↑(X.length j u) ≤ C
  adjacent : ∀ j u v, serial u + 1 = serial v → S j u + ↑(X.length j u) ≤ S j v
  disjoint : ∀ j l a c b d i, j ≠ l →
    S j (a,b,i) + ↑(X.time j a b i) ≤ S l (c,d,i) ∨
    S l (c,d,i) + ↑(X.time l c d i) ≤ S j (a,b,i)

theorem chain [IsOrderedRing α] {S : X.Starts α} {C : α} (h : X.Schedule S C)
    (j : Fin X.n) (u v : Op X.k m) (lt : serial u < serial v) :
    S j u + ↑(X.length j u) ≤ S j v := by
  generalize he : serial v = n at lt
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases eq : serial u + 1 = n
    · exact h.adjacent _ _ _ (eq.trans he.symm)
    obtain ⟨w,hw⟩ := serial_pred v (by omega)
    exact (ih (serial w) (by omega) w rfl (by omega)).trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h.adjacent j w v hw))

end Flat

abbrev Blocks (I : Instance m) := Route.Block I.D (m*I.g) I.g I.q I.R

def flatten (I : Instance m) : Flat m :=
  ⟨m*I.g, Fintype.card (Blocks I), fun a b lap i =>
    let j := orderJobs m I.g a
    let u : Blocks I := orderBlocks I.instanceData j b
    Route.dur I.instanceData j u lap i⟩

theorem common_route (I : Instance m) :
    2*(flatten I).k =
      2*I.D*(m*I.g)*I.g*(∑ c : Fin I.q, I.R^c.val) :=
  Route.circuits

abbrev Starts (I : Instance m) (α : Type) :=
  Route.Starts α (Job m I.g) I.D (m*I.g) I.g I.q I.R m

def outward (I : Instance m) (S : Starts I α) : (flatten I).Starts α :=
  fun a o =>
    let j := orderJobs m I.g a
    S j (orderBlocks I.instanceData j o.1) o.2.1 o.2.2

def inward (I : Instance m) (s : (flatten I).Starts α) : Starts I α :=
  fun j u b i => s ((orderJobs m I.g).symm j)
    ((orderBlocks I.instanceData j).symm u,b,i)

theorem time_in (I : Instance m) (j : Job m I.g) (u : Blocks I) (b : Bool) (i : Fin m) :
    (flatten I).time ((orderJobs m I.g).symm j) ((orderBlocks I.instanceData j).symm u) b i =
      Route.dur I.instanceData j u b i := by
  simp [flatten]

theorem out_schedule (I : Instance m) {S : Starts I α} {C : α}
    (h : Route.Schedule I.instanceData S C) : (flatten I).Schedule (outward I S) C := by
  refine ⟨fun _ _ => h.nn _ _ _ _, fun _ _ => h.done _ _ _ _, ?_, ?_⟩
  · rintro j ⟨a,b,i⟩ ⟨c,d,l⟩ he
    let x := orderJobs m I.g j
    let u : Blocks I := orderBlocks I.instanceData x a
    let v : Blocks I := orderBlocks I.instanceData x c
    apply h.chain x u v b d i l
    rcases (serial_lt a c b d i l).mp (by omega) with hl | ⟨e,hl⟩
    · exact .inl ((orderBlocks_lt I.instanceData x a c).mpr hl)
    · subst c
      exact .inr ⟨rfl,hl⟩
  · intro j l a c b d i hn
    let x := orderJobs m I.g j
    let y := orderJobs m I.g l
    let u : Blocks I := orderBlocks I.instanceData x a
    let v : Blocks I := orderBlocks I.instanceData y c
    exact h.disjoint x y u v b d i (fun e => hn ((orderJobs m I.g).injective e))

theorem in_schedule [IsOrderedRing α] (I : Instance m)
    {s : (flatten I).Starts α} {C : α} (h : (flatten I).Schedule s C) :
    Route.Schedule I.instanceData (inward I s) C := by
  refine ⟨fun _ _ _ _ => h.nn _ _, ?_, ?_, ?_⟩
  · intro j u b i
    rw [← time_in I j u b i]
    exact h.done _ _
  · intro j u v b d i l ho
    rw [← time_in I j u b i]
    apply Flat.chain (flatten I) h
    apply (serial_lt _ _ _ _ _ _).mpr
    rcases ho with h' | ⟨e,h'⟩
    · exact .inl ((orderBlocks_symm_lt I.instanceData j u v).mpr h')
    · subst v
      exact .inr ⟨rfl,h'⟩
  · intro j l u v b d i hn
    rw [← time_in I j u b i, ← time_in I l v d i]
    exact h.disjoint _ _ _ _ b d i (fun e => hn ((orderJobs m I.g).symm.injective e))

theorem schedule_iff [IsOrderedRing α] (I : Instance m) (C : α) :
    (∃ s, (flatten I).Schedule s C) ↔
    (∃ S : Starts I α, Route.Schedule I.instanceData S C) := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨_,in_schedule I hs⟩
  · rintro ⟨S,hS⟩
    exact ⟨_,out_schedule I hS⟩

end
end JS.Public

