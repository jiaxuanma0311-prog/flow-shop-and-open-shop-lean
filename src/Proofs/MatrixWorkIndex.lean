import GapGameWorkIndex
import RouteGrid
import RouteScalarOutput
namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {X Y : Type}

def either (x : Index X) (y : Index Y) : Index (X ⊕ Y) where
  items := x.items.map Sum.inl ++ y.items.map Sum.inr
  distinct := List.nodup_append.mpr ⟨x.distinct.map (fun _ _ => Sum.inl.inj),
    y.distinct.map (fun _ _ => Sum.inr.inj),by intro a h k; cases a <;> simp_all⟩
  covers := by rintro (a|b) <;> simp [x.covers,y.covers]

def optional (x : Index X) : Index (Option X) where
  items := none :: x.items.map some
  distinct := List.nodup_cons.mpr ⟨by simp,x.distinct.map (fun _ _ => Option.some.inj)⟩
  covers := by rintro (_|a) <;> simp [x.covers]

def words (x : Index X) : (n : ℕ) → Index (Fin n → X)
  | 0 => ⟨[Fin.elim0],List.nodup_singleton _,fun _ => List.mem_singleton.mpr
      (funext fun i => Fin.elim0 i)⟩
  | n+1 => (x.prod (words x n)).via (Fin.consEquiv (fun _ => X))

def vectors [DecidableEq X] (x : Index X) (y : Index Y) : Index (X → Y) :=
  (words y x.items.length).via (x.rank.symm.arrowCongr (Equiv.refl _))

def eqFn [DecidableEq Y] (x : Index X) : DecidableEq (X → Y) := fun f g =>
  if h : x.items.map f = x.items.map g then
    isTrue (funext (fun a => List.map_inj_left.mp h a (x.covers a)))
  else isFalse (fun h' => h (congrArg (fun a => x.items.map a) h'))

def slots [LinearOrder X] (x : Index X) (o : X) : Index (Slot o) :=
  either ((x.prod x).select (fun p => p.1 ≤ p.2 ∧ p ≠ (o,o))) x

def axis [DecidableEq X] (x : Index X) : Elimination.Layout X :=
  ⟨x.items, fun i => (x.rank i).val⟩

theorem axis_ok [DecidableEq X] (x : Index X) : (axis x).Correct :=
  fun i => List.getElem?_idxOf (x.covers i)

def get (x : Index X) (hp : 0 < x.items.length) : ℕ → X :=
  let a := x.items.toArray
  fun j => a[j%x.items.length]'(by simpa [a] using Nat.mod_lt j hp)

theorem get_all (x : Index X) (hp : 0 < x.items.length) (v : X) :
    ∃ j, j < x.items.length ∧ get x hp j = v := by
  classical
  have h := List.idxOf_lt_length (x.covers v)
  refine ⟨_,h,?_⟩
  simp only [get,List.getElem_toArray,Nat.mod_eq_of_lt h]
  exact List.idxOf_get h

theorem list_sum [Fintype X] {K : Type} [AddCommMonoid K] (x : Index X) (f : X → K) :
    (x.items.map f).sum = ∑ i, f i := by
  classical
  have h : x.items.toFinset = Finset.univ := by ext i; simp [x.covers]
  rw [←List.sum_toFinset _ x.distinct,h]

abbrev Port := Fin (2^13)
variable {E H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
    [LinearOrder I] [DecidableEq J]
    (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)

abbrev Ticket (t : ℕ) (E J A Ω : Type) :=
  E × Seed (ZMod (t+1)) J × Seed (ZMod (t+1)) A ×
    Paths (Seed (ZMod (t+1)) A × Ω) Port t × (Fin t → Port)

def packJob (Ω : Type) : Ticket t E J (Slot B.o) Ω ≃ Job G B (Start G B) Ω Port Port where
  toFun q := ⟨G.right q.1,q.2.1,((⟨q.1,rfl⟩,q.2.2.1),q.2.2.2.1),q.2.2.2.2⟩
  invFun q := (q.2.2.1.1.1.val,q.2.1,q.2.2.1.1.2,q.2.2.1.2,q.2.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y,u,⟨⟨⟨e,rfl⟩,a⟩,p⟩,z⟩
    rfl

def seeds (P : ℕ) [NeZero P] [DecidableEq X] (x : Index X) :=
  (Index.field P).prod (vectors x (Index.field P))

/-- No dependent loop over a fibre is needed for jobs. The first edge
    determines its right vertex, keeping parallel edges distinct. -/
def jobs (e : Index E) (j : Index J) (a : Index (Slot B.o)) (w : Index Ω) :=
  let Z := words (Index.fin (2^13)) t
  let s := seeds (t+1) a
  (e.prod ((seeds (t+1) j).prod (s.prod (((s.prod w).prod Z).prod Z)))).via (packJob G B Ω)

def stepAt (f : X → Y → X) : (n : ℕ) → X → (Fin n → Y) → ℕ → X
  | _, x, _, 0 => x
  | 0, x, _, _+1 => x
  | n+1, x, z, i+1 => stepAt f n (f x (z 0)) (fun j => z j.succ) i

theorem stepAt_eq (f : X → Y → X) (n : ℕ) (x : X) (z : Fin n → Y) (k : ℕ) :
    stepAt f n x z k = Inner.letter f n x z k := by
  induction n generalizing x k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp only [stepAt,Inner.letter,ih]

def packedRow {K A : Type} (s : Seed K A) : Row K A
  | none => s.1
  | some x => s.2 x

def pathAt (f : Family (t+1) Ω) (e : ℕ) (w : Ω) (j : ℕ) :=
  if h : j < 4^(t+1-e) then f.path e w ⟨j,h⟩ else 0

end MatrixWork
