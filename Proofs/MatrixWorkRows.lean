import MatrixWorkIndex
namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {I K J : Type}

structure Gates (I : Type) where
  bit : I → Bool
  band : I → I → I → Bool
  bnot : I → I → Bool
  copy : I → I → Bool
  one : I → Bool
  zero : I → Bool

structure Gates.Correct (g : Gates I) (C : Circuit I) : Prop where
  bit : ∀ i, g.bit i = true ↔ C.bit i
  band : ∀ i j k, g.band i j k = true ↔ C.band i j k
  bnot : ∀ i j, g.bnot i j = true ↔ C.bnot i j
  copy : ∀ i j, g.copy i j = true ↔ C.copy i j
  one : ∀ i, g.one i = true ↔ C.one i
  zero : ∀ i, g.zero i = true ↔ C.zero i

variable [LinearOrder I] (o : I) [Field K]
def basis {A : Type} [DecidableEq A] (a : Option A) : Row K A :=
  fun i => if i = a then 1 else 0

def pair (i j : I) : Option (Slot o) :=
  if h : (min i j,max i j) = (o,o) then none
  else some (.inl ⟨(min i j,max i j),le_trans (min_le_left _ _) (le_max_left _ _),h⟩)

def gateRows (C : Gates I) (idx : J → I) (u : Seed K J)
    (x : Index I) (y : Index J) : List (Row K (Slot o)) :=
  let xs := x.items
  (xs.filter C.bit).map (fun i => basis (pair o i i) - basis (pair o o i)) ++
  (xs.flatMap fun i => xs.flatMap fun j => (xs.filter (C.band i j)).map
      (fun k => basis (pair o o k) - basis (pair o i j))) ++
  (xs.flatMap fun i => (xs.filter (C.bnot i)).map
      (fun j => basis (pair o o j) - (basis none - basis (pair o o i)))) ++
  (xs.flatMap fun i => (xs.filter (C.copy i)).map
      (fun j => basis (pair o o j) - basis (pair o o i))) ++
  (xs.filter C.one).map (fun i => basis (pair o o i) - basis none) ++
  (xs.filter C.zero).map (fun i => basis (pair o o i)) ++
  xs.map (fun a => u.1 • basis (pair o a o) +
    (y.items.map (fun j => u.2 j • basis (pair o a (idx j)))).sum + basis (some (.inr a)))

theorem basis_eq {A : Type} [DecidableEq A] (a : Option A) : basis (K:=K) a = unitRow a := by
  funext i
  simp [basis,unitRow]

theorem pair_eq (i j : I) : pair o i j = hidx o i j := by
  rfl

theorem gateRows_eq [Fintype J] {C : Gates I} {D : Circuit I} (h : C.Correct D)
    (idx : J → I) (u : Seed K J) (x : Index I) (y : Index J) :
    gateRows o C idx u x y = equations o D idx u x.items := by
  classical
  have b : C.bit = fun i => decide (D.bit i) := by funext i; apply Bool.eq_iff_iff.mpr; simp [h.bit]
  have m : C.band = fun i j k => decide (D.band i j k) := by funext i j k; apply Bool.eq_iff_iff.mpr; simp [h.band]
  have n : C.bnot = fun i j => decide (D.bnot i j) := by funext i j; apply Bool.eq_iff_iff.mpr; simp [h.bnot]
  have c : C.copy = fun i j => decide (D.copy i j) := by funext i j; apply Bool.eq_iff_iff.mpr; simp [h.copy]
  have a : C.one = fun i => decide (D.one i) := by funext i; apply Bool.eq_iff_iff.mpr; simp [h.one]
  have z : C.zero = fun i => decide (D.zero i) := by funext i; apply Bool.eq_iff_iff.mpr; simp [h.zero]
  simp only [gateRows,b,m,n,c,a,z,basis_eq,pair_eq,list_sum]
  rfl

def cached (x : Index I) (y : Index J) (C : Gates I) (idx : J → I) (u : Seed K J) :=
  let l := axis (optional (slots x o))
  (gateRows o C idx u x y).map l.cache

theorem cached_eq [Fintype J] (x : Index I) (y : Index J)
    {C : Gates I} {D : Circuit I} (h : C.Correct D) (idx : J → I) (u : Seed K J) :
    cached o x y C idx u = equations o D idx u x.items := by
  rw [cached,gateRows_eq o h]
  have he : (axis (optional (slots x o))).cache (K:=K) = id :=
    funext (fun r => Elimination.Layout.cache_eq _ (axis_ok _) r)
  simp only [he,List.map_id]

end MatrixWork
