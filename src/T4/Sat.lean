import T4.Base

/-! Signed clauses. true denotes a positive literal. The two clauses for c
    have indices (c,false) and (c,true). The global switch is inr none. -/
namespace FinalT4
variable {C V : Type}

abbrev Formula (C V : Type) := C → Fin 3 → V × Bool

def lit (x : V → Bool) (l : V × Bool) := if l.2 then x l.1 else !(x l.1)
def Mixed (a b c : Bool) := ¬ (a = b ∧ b = c)
def NAE (g : Formula C V) := ∃ x : V → Bool, ∀ c,
  Mixed (lit x (g c 0)) (lit x (g c 1)) (lit x (g c 2))
def SAT (f : Formula C V) := ∃ x : V → Bool, ∀ c, ∃ j, lit x (f c j) = true
def Used (f : Formula C V) := ∀ v, ∃ o : C × Fin 3, (f o.1 o.2).1 = v

def injectLit (C : Type) (l : V × Bool) : (V ⊕ Option C) × Bool := (.inl l.1,l.2)

def transform (f : Formula C V) : Formula (C × Bool) (V ⊕ Option C) :=
  fun (c,b) j =>
    if b then
      if j = 0 then (.inr (some c),false)
      else if j = 1 then injectLit C (f c 2)
      else (.inr none,true)
    else
      if j = 0 then injectLit C (f c 0)
      else if j = 1 then injectLit C (f c 1)
      else (.inr (some c),true)

class Catalog (A : Type) where
  ls : List A
  nodup : ls.Nodup
  mem : ∀ a, a ∈ ls

instance (n : Nat) : Catalog (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩

instance [Catalog C] : Catalog (C × Bool) where
  ls := Catalog.ls (A:=C) ×ˢ [false,true]
  nodup := Catalog.nodup.product (by simp)
  mem := by rintro ⟨c,b⟩; cases b <;> simp [Catalog.mem]

def positions [Catalog C] : List (C × Fin 3) :=
  Catalog.ls ×ˢ List.finRange 3

def occList [Catalog C] [DecidableEq V] (g : Formula C V) (v : V) :=
  positions.filter fun o => decide ((g o.1 o.2).1 = v)

def k [Catalog C] [DecidableEq V] (g : Formula C V) (v : V) :=
  (occList g v).length

def rank [Catalog C] [DecidableEq C] [DecidableEq V] (g : Formula C V) (o : C × Fin 3) :=
  @List.idxOf (C × Fin 3) instBEqOfDecidableEq o (occList g (g o.1 o.2).1)

end FinalT4
