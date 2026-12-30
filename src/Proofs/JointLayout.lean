import SeedExistErase
import JointLabel
namespace FlowShop.CurrentPaths.Joint.Preorder.Meter
open Forest
noncomputable section
variable {A C U V : Type} {T l m r : ℕ}
def Interval (l r : ℕ) (xs : List ℕ) :=
  List.Sorted (· < ·) xs ∧ ∀ i ∈ xs, l ≤ i ∧ i < r

theorem empty_interval (l r : ℕ) : Interval l r [] := by simp [Interval]

theorem concat {xs ys : List ℕ} (lm : l ≤ m) (mr : m ≤ r)
    (a : Interval l m xs) (b : Interval m r ys) : Interval l r (xs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨a.1,b.1,?_⟩,?_⟩
  · intro i hi j hj
    exact lt_of_lt_of_le (a.2 i hi).2 (b.2 j hj).1
  · intro i hi
    rcases List.mem_append.mp hi with u|v
    · exact ⟨(a.2 i u).1,lt_of_lt_of_le (a.2 i u).2 mr⟩
    · exact ⟨lm.trans (b.2 i v).1,(b.2 i v).2⟩

/-- A book uses ordered, disjoint address ranges. Inactive calls may
disappear and active calls may share randomness. -/
inductive Layout : ℕ → ℕ → Book A C U T → Prop
  | nil {l r} (bounds : l ≤ r) : Layout l r []
  | cons {l m r} {x : Cell A C U T} {xs} (lm : l ≤ m)
      (out : ∀ u, Interval l m (x.output u)) (rest : Layout m r xs) : Layout l r (x::xs)
variable {xs ys : Book A C U T}

theorem Layout.bounds (h : Layout l r xs) : l ≤ r := by
  induction h with
  | nil a => exact a
  | cons a _ _ ih => exact a.trans ih

theorem Layout.widen (h : Layout m r xs) (e : l ≤ m) : Layout l r xs := by
  cases h with
  | nil a => exact .nil (e.trans a)
  | cons a out rest =>
    exact .cons (e.trans a) (fun u => ⟨(out u).1,fun i hi =>
      ⟨e.trans ((out u).2 i hi).1,((out u).2 i hi).2⟩⟩) rest

theorem Layout.join (a : Layout l m xs) (b : Layout m r ys) : Layout l r (xs ++ ys) := by
  induction a with
  | nil h => exact b.widen h
  | cons lm out _ ih => exact .cons lm out (ih b)

theorem Layout.guard (a : Layout l r xs) (on : Mode → Bool) :
    Layout l r (xs.map (guarded on)) := by
  induction a with
  | nil h => exact .nil h
  | cons lm out _ ih => exact .cons lm out ih

theorem Layout.fork (coin : A → Mode) (a : Layout l m xs) (b : Layout m r ys) :
    Layout l r (branch coin xs ys) :=
  .cons le_rfl (fun _ => empty_interval _ _) ((a.guard Prod.fst).join (b.guard Prod.snd))

theorem Layout.call (g : Source U T) (s : ℝ) (out : U → List ℕ) (d : ℕ)
    (hr : l ≤ r) (ok : ∀ u, Interval l r (out u)) :
    Layout l r (terminal (A:=A) (C:=C) g s out d) := by
  refine .cons hr ok ?_
  generalize width d - 1 = n
  induction n with
  | zero => exact .nil le_rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons le_rfl (fun _ => empty_interval _ _) ih

theorem Layout.actual (a : Layout l r xs) (g : ℕ → Cell A C U T)
    (same : ∀ i < xs.length, g i = annotate xs i)
    (port : U → V → U) (row : ℕ → A × V) (u : U) (c : C) :
    Interval l r (raw g port row u xs.length c) := by
  induction a generalizing c with
  | nil => exact empty_interval _ _
  | @cons l m r x xs lm out rest ih =>
    have e : g xs.length = x := by rw [same _ (by simp)]; simp [annotate]
    rw [List.length_cons,raw,e]
    refine concat lm rest.bounds ?_ (ih ?_ _)
    · split
      · exact out _
      · exact empty_interval _ _
    · intro i hi
      rw [same i (by simp; omega),annotate,if_neg hi.ne]

theorem Layout.scan (a : Layout l r xs) (port : U → V → U)
    (row : ℕ → A × V) (u : U) (c : C) :
    Interval l r (raw (annotate xs) port row u xs.length c) :=
  a.actual _ (fun _ _ => rfl) port row u c
end
end FlowShop.CurrentPaths.Joint.Preorder.Meter
