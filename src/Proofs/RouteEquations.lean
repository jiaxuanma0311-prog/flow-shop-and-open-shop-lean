import RoutePivot

namespace SharpFlow.Tests
open FlowShop.Game
open scoped Classical
noncomputable section
variable {K I J : Type} [LinearOrder I] [Fintype J] [Field K]
   (o : I) (C : Circuit I) (idx : J → I) (u : Seed K J)

private def collect {A T : Type} (xs : List A) (p : A → Prop) (f : A → T) :=
  (xs.filter fun x => decide (p x)).map f

private theorem mem_collect {A T : Type} {xs : List A} {p : A → Prop} {f : A → T} {v : T} :
    v ∈ collect xs p f ↔ ∃ x, x ∈ xs ∧ p x ∧ f x = v := by
  simp [collect,and_assoc]

def equations (xs : List I) : List (Row K (Slot o)) :=
  collect xs C.bit (fun i => unitRow (hidx o i i) - unitRow (hidx o o i)) ++
  (xs.flatMap fun i => xs.flatMap fun j => collect xs (C.band i j)
      (fun k => unitRow (hidx o o k) - unitRow (hidx o i j))) ++
  (xs.flatMap fun i => collect xs (C.bnot i)
      (fun j => unitRow (hidx o o j) - (unitRow none - unitRow (hidx o o i)))) ++
  (xs.flatMap fun i => collect xs (C.copy i)
      (fun j => unitRow (hidx o o j) - unitRow (hidx o o i))) ++
  collect xs C.one (fun i => unitRow (hidx o o i) - unitRow none) ++
  collect xs C.zero (fun i => unitRow (hidx o o i)) ++
  xs.map (fun a => u.1 • unitRow (hidx o a o) +
    (∑ j, u.2 j • unitRow (hidx o a (idx j))) + unitRow (bidx o a))

theorem equations_spec (xs : List I) (full : ∀ i, i ∈ xs) (r : Row K (Slot o)) :
    r ∈ equations o C idx u xs ↔ Equation o C idx u r := by
  simp only [equations,List.mem_append,or_assoc,List.mem_flatMap,mem_collect,
    List.mem_map,full,true_and]
  constructor
  · rintro (⟨i,h,rfl⟩|⟨i,j,k,h,rfl⟩|⟨i,j,h,rfl⟩|⟨i,j,h,rfl⟩|⟨i,h,rfl⟩|⟨i,h,rfl⟩|⟨i,rfl⟩)
    · exact .bit i h
    · exact .band i j k h
    · exact .bnot i j h
    · exact .copy i j h
    · exact .one i h
    · exact .zero i h
    · exact .linear i
  intro h
  cases h with
  | bit i e => exact .inl ⟨i,e,rfl⟩
  | band i j k e => exact .inr (.inl ⟨i,j,k,e,rfl⟩)
  | bnot i j e => exact .inr (.inr (.inl ⟨i,j,e,rfl⟩))
  | copy i j e => exact .inr (.inr (.inr (.inl ⟨i,j,e,rfl⟩)))
  | one i e => exact .inr (.inr (.inr (.inr (.inl ⟨i,e,rfl⟩))))
  | zero i e => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i,e,rfl⟩)))))
  | linear i => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i,rfl⟩)))))

private theorem collected {A T : Type} (xs : List A) (p : A → Prop) (f : A → T) :
    (collect xs p f).length ≤ xs.length := by
  simp only [collect,List.length_map]
  exact List.length_filter_le ..

private theorem flatbound {A T : Type} (xs : List A) (f : A → List T) (d : ℕ)
    (h : ∀ i, (f i).length ≤ d) :
    (xs.flatMap f).length ≤ xs.length*d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h x
    omega

theorem equations_size (xs : List I) :
    (equations o C idx u xs).length ≤ xs.length^3 + 2*xs.length^2 + 4*xs.length := by
  simp only [equations,List.length_append,List.length_map]
  calc
    _ ≤ xs.length + xs.length*(xs.length*xs.length) +
          xs.length*xs.length + xs.length*xs.length + xs.length + xs.length + xs.length := by
      repeat' apply Nat.add_le_add
      · exact collected ..
      · exact flatbound _ _ _ (fun _ => flatbound _ _ _ (fun _ => collected ..))
      · exact flatbound _ _ _ (fun _ => collected ..)
      · exact flatbound _ _ _ (fun _ => collected ..)
      · exact collected ..
      · exact collected ..
      · exact le_rfl
    _ = _ := by ring

variable {E X Y H S : Type} {t : ℕ} [Fact (t+1).Prime]
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)

def circuitRows (xs : List I) (full : ∀ i, i ∈ xs)
    (cs : List (Option (Slot B.o))) (hc : ∀ i, i ∈ cs) : Rows G B where
  coords := cs
  full := hc
  rows u e := equations B.o (B.C (G.left e)) (B.idx e) u xs
  valid u _ := equations_spec _ _ _ u xs full

end
end SharpFlow.Tests
