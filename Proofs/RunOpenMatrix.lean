import RunOpenExact
import RunOpenReal

/-! Reindex both sides by the consecutive integers of the actual
    output array. Both schedule transports preserve the same real
    deadline and positive entries. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}


abbrev Array2 (d : Nat) := Fin d → Fin d → Nat

def array (xs : List Index) (A : Index → Index → Nat) : Array2 xs.length :=
  fun i j => A (xs.get i) (xs.get j)

def axisValue {d : Nat} (Q : Array2 d) (b : Bool) (i j : Fin d) :=
  if b then Q j i else Q i j

structure FiniteBalanced {d : Nat} (Q : Array2 d) : Prop where
  positive : 0 < d
  entry : ∀ i j, Q i j ≤ 4
  loads : ∀ i b, (List.ofFn (axisValue Q b i)).sum = 6 ∧
    ((List.ofFn (axisValue Q b i)).filter (fun x => decide (0 < x))).length ≤ 4

theorem get_index {xs : List Index} (nd : xs.Nodup) (i : Fin xs.length) :
    rank (xs.get i) xs = i.val := rank_index nd (List.getElem?_eq_getElem i.isLt)

theorem get_inj {xs : List Index} (nd : xs.Nodup) {i j : Fin xs.length}
    (eq : xs.get i = xs.get j) : i = j :=
  Fin.ext ((get_index nd i).symm.trans ((congrArg (fun x => rank x xs) eq).trans (get_index nd j)))

def locate (xs : List Index) (x : Index) (h : x ∈ xs) : Fin xs.length :=
  ⟨rank x xs,(rank_hit h).1⟩

theorem at_locate (xs : List Index) (x : Index) (h : x ∈ xs) : xs.get (locate xs x h) = x := by
  have a := (rank_hit h).2
  rw [List.getElem?_eq_getElem (rank_hit h).1] at a
  exact Option.some.inj a

theorem map_array {B : Type} (xs : List Index) (f : Index → B) :
    xs.map f = List.ofFn (fun i => f (xs.get i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_map,List.getElem_ofFn]
    rfl

theorem finite_balanced {xs A} (h : Balanced xs A) : FiniteBalanced (array xs A) := by
  refine ⟨h.positive_size,fun i j => h.entry _ _,?_⟩
  intro i b
  have eq : List.ofFn (axisValue (array xs A) b i) = xs.map (scan A b (xs.get i)) := by
    exact (map_array xs (scan A b (xs.get i))).symm
  rw [eq,List.filter_map,List.length_map]
  exact h.rows_columns _ (List.get_mem _ _) b

structure FiniteSchedule {d : Nat} (Q : Array2 d) (T : ℝ) (s : Fin d → Fin d → ℝ) : Prop where
  nonnegative : ∀ x y, 0 < Q x y → 0 ≤ s x y
  finish : ∀ x y, 0 < Q x y → s x y + Q x y ≤ T
  separate : ∀ x y u v, 0 < Q x y → 0 < Q u v → (x = u ∨ y = v) →
    (x ≠ u ∨ y ≠ v) → (s x y + Q x y ≤ s u v ∨ s u v + Q u v ≤ s x y)

def FiniteBest {d : Nat} (Q : Array2 d) (T : ℝ) :=
  (∃ s, FiniteSchedule Q T s) ∧ ∀ D s, FiniteSchedule Q D s → T ≤ D

variable {xs : List Index} {A : Index → Index → Nat} {T : ℝ}

theorem pull (h : Balanced xs A) {s} (u : RealSchedule A T s) :
    FiniteSchedule (array xs A) T (fun i j => s (xs.get i) (xs.get j)) := by
  refine ⟨fun _ _ => u.nonnegative _ _,fun _ _ => u.finish _ _,?_⟩
  intro x y i j p q same diff
  apply u.separate _ _ _ _ p q
  · exact same.imp (congrArg xs.get) (congrArg xs.get)
  · exact diff.imp (fun z e => z (get_inj h.distinct e)) (fun z e => z (get_inj h.distinct e))

def liftSchedule (xs : List Index) (s : Fin xs.length → Fin xs.length → ℝ) (x y : Index) :=
  if h : x ∈ xs then
    if g : y ∈ xs then s (locate xs x h) (locate xs y g) else 0
  else 0

theorem push (h : Balanced xs A) {s} (u : FiniteSchedule (array xs A) T s) :
    RealSchedule A T (liftSchedule xs s) := by
  have p (x y : Index) (hx : x ∈ xs) (hy : y ∈ xs) :
      array xs A (locate xs x hx) (locate xs y hy) = A x y := by simp only [array,at_locate]
  constructor
  · intro x y e
    obtain ⟨hx,hy⟩ := h.support _ _ e
    simp only [liftSchedule,dif_pos hx,dif_pos hy]
    exact u.nonnegative _ _ (by rw [p]; exact e)
  · intro x y e
    obtain ⟨hx,hy⟩ := h.support _ _ e
    simp only [liftSchedule,dif_pos hx,dif_pos hy]
    rw [←p x y hx hy] at e ⊢
    exact u.finish _ _ e
  · intro x y i j e g same diff
    obtain ⟨hx,hy⟩ := h.support _ _ e
    obtain ⟨hi,hj⟩ := h.support _ _ g
    simp only [liftSchedule,dif_pos hx,dif_pos hy,dif_pos hi,dif_pos hj]
    rw [←p x y hx hy,←p i j hi hj]
    rw [←p x y hx hy] at e
    rw [←p i j hi hj] at g
    apply u.separate _ _ _ _ e g
    · rcases same with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases diff with a|a
      · exact Or.inl (fun eq => a (by simpa only [at_locate] using congrArg xs.get eq))
      · exact Or.inr (fun eq => a (by simpa only [at_locate] using congrArg xs.get eq))

theorem finite_best (h : Balanced xs A) (best : RealBest A T) : FiniteBest (array xs A) T := by
  obtain ⟨⟨s,ok⟩,opt⟩ := best
  exact ⟨⟨_,pull h ok⟩,fun _ _ u => opt _ _ (push h u)⟩

#print axioms finite_best

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
