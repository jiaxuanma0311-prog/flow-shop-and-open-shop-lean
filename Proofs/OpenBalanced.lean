import OpenResult
import OpenSquare

namespace FlowShop.OpenShop.Global.Assembly.Construction
open Padding

theorem injective_list {A B : Type} {xs : List A} (f : A → B) (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih d (fun x hx y hy =>
      inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro bad
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp bad
    have e := inj x (List.mem_cons_of_mem _ hx) a (by simp) eq
    exact no (e ▸ hx)

def scan (A : Index → Index → Nat) (axis : Bool) (x y : Index) :=
  if axis then A y x else A x y

theorem slot_injective {P : Matrix} {L : Vertex → Nat} (low : ∀ z, 3 ≤ L z)
    {a b} (ha : 0 < cost P L a) (hb : 0 < cost P L b) (axis : Bool)
    (s : coord axis a = coord axis b) (d : coord (!axis) a = coord (!axis) b) : a = b := by
  have eq : decodeCell (coord false a) (coord true a) =
      decodeCell (coord false b) (coord true b) := by
    cases axis <;> simp only [Bool.not_false,Bool.not_true] at d <;> rw [s,d]
  rwa [decode_coord low a ha,decode_coord low b hb] at eq

theorem scan_at {P : Matrix} {L : Vertex → Nat} (low : ∀ z, 3 ≤ L z)
    {a} (ha : 0 < cost P L a) (axis : Bool) :
    scan (table P L) axis (coord axis a) (coord (!axis) a) = cost P L a := by
  cases axis <;> exact table_coord low a ha

theorem scan_pos {P : Matrix} {L : Vertex → Nat} {x y axis}
    (h : 0 < scan (table P L) axis x y) :
    ∃ a, coord axis a = x ∧ coord (!axis) a = y ∧ 0 < cost P L a := by
  cases axis
  · change 0 < table P L x y at h
    obtain ⟨u,v,e⟩ := table_pos h
    exact ⟨_,u,v,e ▸ h⟩
  · change 0 < table P L y x at h
    obtain ⟨u,v,e⟩ := table_pos h
    exact ⟨_,v,u,e ▸ h⟩

theorem remove_zero (f : Index → Nat) (xs : List Index) :
    ((xs.filter (fun x => decide (0 < f x))).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : 0 < f x
    · simp [h,ih]
    · simp [show f x = 0 by omega,ih]

variable {m n : Nat} (i j k : Cl n → Var m)

noncomputable def square := table (graph i j k) (padLoad i j k)

theorem square_support {x y} (h : 0 < square i j k x y) :
    x ∈ indices m n ∧ y ∈ indices m n := by
  unfold square at h
  obtain ⟨a,b,e⟩ := table_pos h
  rw [e] at h
  exact ⟨(indices_spec i j k _).mpr (present i j k ((coord_iff _ _ _).mp a) h),
    (indices_spec i j k _).mpr (present i j k ((coord_iff _ _ _).mp b) h)⟩

theorem square_gap (T : Nat) :
    (∃ s, Scheduled (square i j k) T s) ↔ 6 ≤ T ∧ (Sat i j k ∨ 8 ≤ T) :=
  (schedule_table (fun z => (pad_bounds i j k z).1)).trans (padded_gap i j k T)

theorem scan_list (x : Index) (hx : x ∈ indices m n) (axis : Bool) :
    ∃ ys : List Index, ys.Nodup ∧ ys.length ≤ 4 ∧
      (ys.map (scan (square i j k) axis x)).sum = 6 ∧
      ∀ y, y ∈ ys ↔ 0 < scan (square i j k) axis x y := by
  let P := graph i j k
  let L := padLoad i j k
  have low : ∀ z, 3 ≤ L z := fun z => (pad_bounds i j k z).1
  have h : Used i j k x.1 := (indices_spec i j k _).mp hx
  obtain ⟨xs,nd,len,sum,spec⟩ := incident_list i j k h (direction axis x.1) x.2
  have ok : ∀ a ∈ xs, coord axis a = x ∧ 0 < cost P L a := by
    intro a ha
    obtain ⟨d,u⟩ := (spec a).mp ha
    exact ⟨(coord_iff _ _ _).mpr d,u⟩
  let f := coord (!axis)
  have at_y : ∀ a ∈ xs, scan (square i j k) axis x (f a) = cost P L a := by
    intro a ha
    obtain ⟨d,u⟩ := ok a ha
    rw [← d]
    exact scan_at low u axis
  refine ⟨xs.map f,injective_list f nd ?_,by simpa using len,?_,?_⟩
  · intro a ha b hb
    exact slot_injective low (ok a ha).2 (ok b hb).2 axis ((ok a ha).1.trans (ok b hb).1.symm)
  · rw [List.map_map,List.map_congr_left (f:=scan (square i j k) axis x ∘ f) (g:=cost P L) at_y]
    exact sum
  · intro y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      rw [at_y a ha]
      exact (ok a ha).2
    · intro hy
      unfold square at hy
      obtain ⟨a,d,u,kp⟩ := scan_pos hy
      exact List.mem_map.mpr ⟨a,(spec a).mpr ⟨(coord_iff _ _ _).mp d,kp⟩,u⟩

theorem load_and_degree (x : Index) (hx : x ∈ indices m n) (axis : Bool) :
    ((indices m n).map (scan (square i j k) axis x)).sum = 6 ∧
    ((indices m n).filter (fun y => decide (0 < scan (square i j k) axis x y))).length ≤ 4 := by
  let f := scan (square i j k) axis x
  let ys := (indices m n).filter (fun y => decide (0 < f y))
  obtain ⟨zs,d,a,s,r⟩ := scan_list i j k x hx axis
  have same : ∀ y, y ∈ ys ↔ y ∈ zs := by
    intro y
    rw [List.mem_filter,decide_eq_true_eq,r]
    refine ⟨And.right,fun p => ⟨?_,p⟩⟩
    cases axis
    · exact (square_support i j k p).2
    · exact (square_support i j k p).1
  have yd : ys.Nodup := (indices_size m n).1.filter _
  have b := budget id f f ys zs yd (fun _ _ _ _ eq => eq)
    (fun y h => (same y).mp h) (fun _ _ => rfl)
  have c := budget id f f zs ys d (fun _ _ _ _ eq => eq)
    (fun y h => (same y).mpr h) (fun _ _ => rfl)
  have eq : (ys.map f).sum = (zs.map f).sum := Nat.le_antisymm b.2 c.2
  exact ⟨(remove_zero f (indices m n)).symm.trans (eq.trans s),Nat.le_trans b.1 a⟩

end FlowShop.OpenShop.Global.Assembly.Construction
