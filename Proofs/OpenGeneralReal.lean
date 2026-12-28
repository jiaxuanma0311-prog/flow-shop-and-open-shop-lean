import OpenGeneral
import RunOpenMatrix

namespace FlowShop.OpenShop.Global.Assembly.Construction.Six
open Padding
open Sparse

structure RealBase (P : Matrix) (T : ℝ) (s : Edge → ℝ) : Prop where
  nonnegative : ∀ e, 0 < P e → 0 ≤ s e
  finish : ∀ e, 0 < P e → s e + P e ≤ T
  separate : ∀ e f, Meet e f → 0 < P e → 0 < P f →
    (s e + P e ≤ s f ∨ s f + P f ≤ s e)

def Optimal (P : Matrix) (t : ℝ) : Prop :=
  (∃ s, RealBase P t s) ∧ ∀ T s, RealBase P T s → t ≤ T

theorem round_input {P : Matrix} {t : ℝ} {s} (h : RealBase P t s) :
    Base P ⌊t⌋₊ (fun e => ⌊s e⌋₊) := by
  refine ⟨fun e p => round_le (h.nonnegative e p) (h.finish e p),?_⟩
  intro e f m p q
  exact (h.separate e f m p q).imp (round_le (h.nonnegative e p)) (round_le (h.nonnegative f q))

theorem cast_input {P : Matrix} {t : Nat} {s} (h : Base P t s) :
    RealBase P t (fun e => (s e : ℝ)) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _,fun e p => cast_le (h.fin e p),?_⟩
  intro e f m p q
  exact (h.sep e f m p q).imp cast_le cast_le

namespace Graph
variable {P : Matrix} (g : Graph P)

theorem opt_real {t : ℝ} (h : Optimal P t) (ht : 6 ≤ t) : RealBest g.cells t := by
  obtain ⟨⟨s,base⟩,lower⟩ := h
  have a : 6 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  obtain ⟨r,z⟩ := g.extend a (round_input base)
  have w := from_integer z
  refine ⟨⟨_,w.nonnegative,?_,w.separate⟩,?_⟩
  · intro x y p
    exact le_trans (w.finish x y p) (Nat.floor_le (by linarith))
  · intro D f hf
    obtain ⟨s',q⟩ := g.restrict (to_integer hf)
    have u := lower _ _ (cast_input q)
    have nonneg : 0 ≤ D := by
      by_cases hn : D ≤ 0
      · have hz : ⌊D⌋₊ ≤ 0 := Nat.floor_le_of_le (by simpa using hn)
        rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero] at u
        linarith
      · exact le_of_not_ge hn
    exact le_trans u (Nat.floor_le nonneg)

theorem finite_opt {t : ℝ} (h : RealBest g.cells t) :
    FiniteBest (array g.axes g.cells) t := by
  obtain ⟨⟨s,hs⟩,lower⟩ := h
  refine ⟨⟨fun i j => s (g.axes.get i) (g.axes.get j),?_,?_,?_⟩,?_⟩
  · exact fun _ _ => hs.nonnegative _ _
  · exact fun _ _ => hs.finish _ _
  · intro x y i j p q same diff
    apply hs.separate _ _ _ _ p q
    · exact same.imp (congrArg g.axes.get) (congrArg g.axes.get)
    · exact diff.imp (fun z e => z (get_inj g.unique e)) (fun z e => z (get_inj g.unique e))
  intro D r hr
  apply lower D (liftSchedule g.axes r)
  have at_xy (x y : Index) (hx : x ∈ g.axes) (hy : y ∈ g.axes) :
      array g.axes g.cells (locate g.axes x hx) (locate g.axes y hy) = g.cells x y := by
    simp only [array,at_locate]
  constructor
  · intro x y p
    obtain ⟨hx,hy⟩ := g.contained p
    simp only [liftSchedule,dif_pos hx,dif_pos hy]
    exact hr.nonnegative _ _ (by rw [at_xy]; exact p)
  · intro x y p
    obtain ⟨hx,hy⟩ := g.contained p
    simp only [liftSchedule,dif_pos hx,dif_pos hy]
    rw [←at_xy x y hx hy] at p ⊢
    exact hr.finish _ _ p
  · intro x y i j p q same diff
    obtain ⟨hx,hy⟩ := g.contained p
    obtain ⟨hi,hj⟩ := g.contained q
    simp only [liftSchedule,dif_pos hx,dif_pos hy,dif_pos hi,dif_pos hj]
    rw [←at_xy x y hx hy,←at_xy i j hi hj]
    rw [←at_xy x y hx hy] at p
    rw [←at_xy i j hi hj] at q
    apply hr.separate _ _ _ _ p q
    · rcases same with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases diff with a | a
      · exact Or.inl (fun eq => a (by simpa only [at_locate] using congrArg g.axes.get eq))
      · exact Or.inr (fun eq => a (by simpa only [at_locate] using congrArg g.axes.get eq))

def Shape {d : Nat} (Q : Array2 d) : Prop :=
  ∀ i b, (List.ofFn (axisValue Q b i)).sum = 6 ∧
    ((List.ofFn (axisValue Q b i)).filter (fun x => decide (0 < x))).length ≤ 4

theorem shape : Shape (array g.axes g.cells) := by
  intro i b
  have eq : List.ofFn (axisValue (array g.axes g.cells) b i) =
      g.axes.map (scan g.cells b (g.axes.get i)) :=
    (map_array g.axes (scan g.cells b (g.axes.get i))).symm
  rw [eq,List.filter_map,List.length_map]
  exact g.load_and_degree _ (List.get_mem _ _) b

/-- The six-copy lemma for arbitrary finite simple bipartite graphs. -/
theorem lemma9 {t : ℝ} (h : Optimal P t) (ht : 6 ≤ t) :
    g.axes.length = 3 * g.vertices.length ∧ g.axes.Nodup ∧
    (∀ a b, 0 < cost P g.fill a → 0 < cost P g.fill b →
      (ends a = ends b ∨ ends a = (ends b).swap) → a = b) ∧
    Shape (array g.axes g.cells) ∧ FiniteBest (array g.axes g.cells) t :=
  ⟨g.count,g.unique,fun _ _ ha hb e => g.no_parallel ha hb e,
    g.shape,g.finite_opt (g.opt_real h ht)⟩

#print axioms lemma9
end Graph
end FlowShop.OpenShop.Global.Assembly.Construction.Six
