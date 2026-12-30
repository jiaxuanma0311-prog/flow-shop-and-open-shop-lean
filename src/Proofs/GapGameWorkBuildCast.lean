import GapGameWorkBuildCodes
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open Raw
variable {l c d : ℕ} {J S K U : Type}
    {input : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)} {bits : S ↪ (K → Bool)} {g : (J → U) → Option S}

section
open Raw.Recode
variable [Fintype S] [Fintype K]
def convert [DecidableEq S] [DecidableEq K] (Y : Index S) (V : Index K) (bits : S ↪ (K → Bool)) (B : Gate l input code g) :
    Gate (Fintype.card (Tape l c S K)) input bits g := by
  let tape : Index (Tape l c S K) :=
    (Index.fin l).sum ((V.opt).sum ((Index.fin (c+1)).sum (Y.prod (Index.fin (c+2)))))
  let f := number tape
  refine  { net := rename f (net bits B), yes := f (old B.yes)
            read := fun j => f ∘ old ∘ B.read j
            write := f ∘ answer
            sound := ?_, complete := ?_ }
  · intro z row hh hr
    have h := (renamed f _ _ z).mp hh
    have good : B.net.Accept B.yes (z ∘ f ∘ old) :=
      ⟨h.ok,fun i j k e => h.band _ _ _ (.inl ⟨i,j,k,e,rfl,rfl,rfl⟩),
       fun i j e => h.bnot _ _ (.inl ⟨i,j,e,rfl,rfl⟩),
       fun i j e => h.copy _ _ ⟨i,j,e,rfl,rfl⟩,
       fun i e => h.one _ (.inl ⟨i,e,rfl⟩),fun i e => h.zero _ (.inl ⟨i,e,rfl⟩)⟩
    obtain ⟨s,hs,out⟩ := B.sound _ row good hr
    exact ⟨s,hs,read bits B h out⟩
  · intro row s hs
    obtain ⟨v,h,w,r⟩ := B.complete row s hs
    let z := fill bits B v s ∘ f.symm
    have e : z ∘ f = fill bits B v s := by ext; simp [z]
    refine ⟨z,(renamed f _ _ z).mpr (e.symm ▸ supply bits B h w),?_,?_⟩
    · change (z ∘ f) ∘ answer = _
      rw [e]; rfl
    · intro j
      change (z ∘ f) ∘ old ∘ B.read j = _
      rw [e]; exact r j


end
def protect [Fintype J] [DecidableEq J] (Q : Index J) (V : Index U) [Nonempty U]
    (B : Gate l input bits g) (covered : ∃ w, Codes input w) :
    Chip (Fintype.card (Wires l J d)) input bits g := by
  let cap := limit V input
  have validCode := limit_valid V input covered
  let tape : Index (Wires l J d) :=
    (Index.fin l).sum (Q.prod ((Index.fin (d+1)).sum (Index.fin (d+2))))
  let f := number tape
  refine  { net := rename f (guard B cap), yes := f (pin B.yes)
            read := fun j => f ∘ pin ∘ B.read j
            write := f ∘ pin ∘ B.write
            sound := ?_, complete := ?_ }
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


#print axioms convert
#print axioms protect
end FlowShop.Game.Projection.Bundle.Apply.Work.Build


namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
abbrev NAND := SharpFlow.Advice.Eliminate.Net
namespace NAND
open SharpFlow.Advice.Eliminate.Net
variable {Y A : Type}

def compare (p q : NAND A) : NAND A :=
  (p.conj q).disj (p.neg.conj q.neg)

theorem compare_yes (p q : NAND A) (w : A → Bool) :
    (compare p q).run w = true ↔ p.run w = q.run w := by
  unfold compare
  simp only [disj_eval,conj_eval,neg_eval]
  cases p.run w <;> cases q.run w <;> decide

theorem compare_size (p q : NAND A) :
    (compare p q).size = 2*p.size + 2*q.size + 9 := by
  simp only [compare,size_disj,size_conj,size_neg]
  omega

def meet (one : A) (g : Y → NAND A) : List Y → NAND A
  | [] => .ret one
  | a :: l => (g a).conj (meet one g l)

theorem meet_yes (one : A) (g : Y → NAND A) (l : List Y) (w : A → Bool)
    (h : w one = true) : (meet one g l).run w = true ↔ ∀ x ∈ l, (g x).run w = true := by
  induction l with
  | nil => simp [meet,run,h]
  | cons x l ih => simp [meet,ih]

theorem meet_all (one : A) (g : Y → NAND A) (s : Index Y) (w : A → Bool)
    (h : w one = true) : (meet one g s.items).run w = true ↔ ∀ x, (g x).run w = true := by
  rw [meet_yes one g s.items w h]
  simp [s.covers]

theorem meet_size (one : A) (g : Y → NAND A) (l : List Y) {m : ℕ}
    (h : ∀ x, (g x).size ≤ m) : (meet one g l).size ≤ l.length * (m+2) := by
  induction l with
  | nil => simp [meet,size]
  | cons x l ih =>
    rw [meet,size_conj,List.length_cons,Nat.succ_mul]
    have := h x
    omega

def any (zero : A) (g : Y → NAND A) : List Y → NAND A
  | [] => .ret zero
  | a :: l => (g a).disj (any zero g l)

theorem any_yes (zero : A) (g : Y → NAND A) (l : List Y) (w : A → Bool)
    (h : w zero = false) :
    (any zero g l).run w = true ↔ ∃ x ∈ l, (g x).run w = true := by
  induction l with
  | nil => simp [any,run,h]
  | cons x l ih => simp [any,ih]

theorem any_size (zero : A) (g : Y → NAND A) (l : List Y) {m : ℕ}
    (h : ∀ x, (g x).size ≤ m) : (any zero g l).size ≤ l.length * (m+3) := by
  induction l with
  | nil => simp [any,size]
  | cons x l ih =>
    rw [any,size_disj,List.length_cons,Nat.succ_mul]
    have := h x
    omega

end NAND
end FlowShop.Game.Projection.Bundle.Apply.Work.Build

