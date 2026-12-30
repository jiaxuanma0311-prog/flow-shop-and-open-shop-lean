import EliminatePolarity
namespace SharpFlow.Advice.Eliminate.Sampling
open scoped Classical
noncomputable section
namespace Circuit
variable {X Y : Type}

def every (f : X → Net Port) : List X → Net Port
  | [] => .ret (.lit true)
  | a::l => (f a).conj (every f l)

theorem every_eval (f : X → Net Port) (l : List X) (x w : Bits) :
    (every f l).run (read x w) = true ↔ ∀ a ∈ l, (f a).run (read x w) = true := by
  induction l with
  | nil => simp [every,Net.run,read]
  | cons a l ih => simp [every,ih]

theorem every_size (f : X → Net Port) (l : List X) (b : ℕ) (h : ∀ a, (f a).size ≤ b) :
    (every f l).size ≤ l.length*(b+2) := by
  induction l with
  | nil => simp [every,Net.size]
  | cons a l ih =>
    simp only [every,Net.size_conj,List.length_cons,Nat.add_mul,one_mul]
    have := h a
    omega

variable [Fintype X] [Fintype Y]
def all (f : X → Net Port) := every f (materialize id)
def some (f : X → Net Port) := (all (fun x => (f x).neg)).neg

theorem all_eval (f : X → Net Port) (x w : Bits) :
    (all f).run (read x w) = true ↔ ∀ a, (f a).run (read x w) = true := by
  rw [all,every_eval]
  exact ⟨fun h a => h a (List.mem_ofFn.mpr ⟨Fintype.equivFin X a,by simp⟩),fun h a _ => h a⟩

theorem some_eval (f : X → Net Port) (x w : Bits) :
    (some f).run (read x w) = true ↔ ∃ a, (f a).run (read x w) = true := by
  rw [some,Net.neg_eval,Bool.not_eq_true',← Bool.not_eq_true,all_eval]
  simp

theorem all_size (f : X → Net Port) (b : ℕ) (h : ∀ a, (f a).size ≤ b) :
    (all f).size ≤ Fintype.card X*(b+2) := by
  simpa [all,materialize] using every_size f (materialize id) b h

theorem some_size (f : X → Net Port) (b : ℕ) (h : ∀ a, (f a).size ≤ b) :
    (some f).size ≤ Fintype.card X*(b+3)+1 := by
  rw [some,Net.size_neg]
  exact Nat.add_le_add_right (all_size _ (b+1) (fun a => by simp [h a])) _

def coordGate (pin : ℕ → Port) (x : X) (y z : Y) : Net Port :=
  let v : Net Port := .ret (pin (Fintype.equivFin (X × Y) (x,z)).val)
  if y = z then v else v.neg

def oneHot (X Y : Type) [Fintype X] [Fintype Y] (pin : ℕ → Port) : Net Port :=
  all (fun x : X => some (fun y : Y => all (coordGate pin x y)))

theorem oneHot_size (pin : ℕ → Port) :
    (oneHot X Y pin).size ≤ Fintype.card X *
      (Fintype.card Y * (Fintype.card Y*3+3)+3) := by
  apply all_size _ (Fintype.card Y * (Fintype.card Y*3+3)+1)
  intro x
  apply some_size _ (Fintype.card Y*3)
  intro y
  apply all_size _ 1
  intro z
  unfold coordGate
  split <;> simp [Net.size]

theorem coord_eval (pin : ℕ → Port) (x w r : Bits)
    (hr : ∀ i, read x w (pin i) = atBit r i) (a : X) (y z : Y) :
    (coordGate pin a y z).run (read x w) = true ↔
    (atBit r (Fintype.equivFin (X × Y) (a,z)).val = true ↔ y = z) := by
  by_cases h : y = z <;> simp [coordGate,h,Net.run,hr]

variable [Nonempty Y]
theorem oneHot_eval (pin : ℕ → Port) (x w r : Bits)
    (hr : ∀ i, read x w (pin i) = atBit r i)
    (len : r.length = Fintype.card X * Fintype.card Y) :
    (oneHot X Y pin).run (read x w) = exactMap X Y r := by
  apply Bool.eq_iff_iff.mpr
  simp only [oneHot,all_eval,some_eval,coord_eval pin x w r hr]
  constructor
  · intro h
    choose f hf using h
    have e : encodeMap f = r := by
      apply List.ext_getElem
      · rw [map_width,len]
      intro i h₁ h₂
      let j : Fin (Fintype.card (X × Y)) := ⟨i,by rw [Fintype.card_prod,← len];exact h₂⟩
      obtain ⟨⟨a,z⟩,he⟩ := (Fintype.equivFin (X × Y)).surjective j
      have hr' := (coord f a z).trans (hf a z).symm
      rw [he] at hr'
      apply Bool.eq_iff_iff.mpr
      simpa [j,atBit,h₁,h₂] using hr'
    rw [← e]
    exact exact_encoded _
  · intro ok a
    let f : X → Y := parse r
    have eq : encodeMap f = r := beq_iff_eq.mp ok
    exact ⟨f a,fun z => by rw [←eq];exact coord f a z⟩
end Circuit
end
end SharpFlow.Advice.Eliminate.Sampling
