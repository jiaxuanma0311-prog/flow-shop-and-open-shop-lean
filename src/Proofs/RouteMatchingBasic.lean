import RouteGraph
namespace SharpFlow.Tests.Ports.Search
open Finset FlowShop.Walk
set_option maxHeartbeats 800000
variable {X : Type} [DecidableEq X]

abbrev Matrix (X : Type) := X → X → ℕ
abbrev Path (X : Type) := List (X × X)
abbrev Node (X : Type) := X × Path X
abbrev Frontier (X : Type) := List (Node X)

/-- Swaps act in list order. Evaluating a path takes one pass. -/
def act : Path X → X → X
  | [], x => x
  | (a,b)::p, x => act p (if x = a then b else if x = b then a else x)

def asPerm : Path X → Equiv.Perm X
  | [] => Equiv.refl _
  | (a,b)::p => (Equiv.swap a b).trans (asPerm p)

theorem perm_act (p : Path X) (x : X) : asPerm p x = act p x := by
  induction p generalizing x with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,b⟩
    rw [asPerm,Equiv.trans_apply,Equiv.swap_apply_def,act,ih]

theorem act_append (p q : Path X) (x : X) : act (p++q) x = act q (act p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,b⟩
    rw [List.cons_append,act,act,ih]

/-- Packed alternating paths. Each reached row x stores swaps moving its
    hole to x while preserving the valid assignments at the other rows. -/
def seen (f : Frontier X) := (f.map Prod.fst).toFinset

theorem member {f : Frontier X} {x : X} :
    x ∈ seen f ↔ ∃ p, (x,p) ∈ f := by
  simp only [seen,List.mem_toFinset,List.mem_map]
  exact ⟨by rintro ⟨⟨a,p⟩,h,rfl⟩;exact ⟨p,h⟩,by rintro ⟨p,h⟩;exact ⟨(x,p),h,rfl⟩⟩

/-- Enumerate an edge from a reached row to a new hole, or close the
    path by hitting the column reserved for the root. -/
def test (A : Matrix X) (p : Path X) (r : X) (f : Frontier X) (v : Node X × X) : Bool :=
  (decide (v.2 = r) || !(f.any fun u => decide (u.1 = v.2))) &&
    decide (0 < A v.1.1 (act p v.2))

theorem test_ok {A : Matrix X} {p : Path X} {r : X} {f : Frontier X}
    {x y : X} {w : Path X} :
    test A p r f ((x,w),y) = true ↔
      (y = r ∨ y ∉ seen f) ∧ 0 < A x (act p y) := by
  simp [test,seen,List.any_eq_true,←Bool.not_eq_true,List.mem_map]

/-- First hit, plus the number of inspected records. -/
def pick {U : Type} (b : U → Bool) : List U → Option U × ℕ
  | [] => (none,0)
  | x::xs => if b x then (some x,1) else
    let t := pick b xs
    (t.1,t.2+1)

theorem pick_size {U : Type} (b : U → Bool) (l : List U) : (pick b l).2 ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [pick,List.length_cons]
    split
    · simp
    exact Nat.succ_le_succ ih

theorem pick_sound {U : Type} (b : U → Bool) (l : List U)
    (found : ∃ x ∈ l, b x = true) :
    ∃ x, (pick b l).1 = some x ∧ x ∈ l ∧ b x = true := by
  induction l with
  | nil => simp at found
  | cons a l ih =>
    by_cases h : b a = true
    · exact ⟨a,by simp [pick,h]⟩
    obtain ⟨x,hx,yes⟩ := found
    have m : x ∈ l := (List.mem_cons.mp hx).resolve_left (by rintro rfl; exact h yes)
    obtain ⟨z,e,mem,ok⟩ := ih ⟨x,m,yes⟩
    exact ⟨z,by simp [pick,h,e,mem,ok]⟩

section
variable [Fintype X] {A : Matrix X} {d : ℕ}

/-- The reached rows cannot send all their weight into fewer columns.
    This argument only proves that the explicit search succeeds. -/
theorem exit (h : Regular A (d+1)) (p : Path X) {r : X} {s : Finset X}
    (root : r ∈ s) :
    ∃ x ∈ s, ∃ y : X, (y = r ∨ y ∉ s) ∧ 0 < A x (act p y) := by
  by_contra! bad
  have exact_sum (x : X) (hx : x ∈ s) :
      ∑ y ∈ s.erase r, A x (act p y) = d+1 := by
    have eq := Equiv.sum_comp (asPerm p) (A x)
    simp_rw [perm_act] at eq
    rw [←h.rows x,←eq]
    apply sum_subset (subset_univ _)
    intro y _ hy
    have why : y = r ∨ y ∉ s := by
      by_cases same : y = r
      · exact Or.inl same
      exact Or.inr fun m => hy (mem_erase.mpr ⟨same,m⟩)
    exact Nat.eq_zero_of_le_zero (bad x hx y why)
  have sub : s.card * (d+1) ≤ (s.erase r).card * (d+1) := by
    calc
      _ = ∑ x ∈ s, ∑ y ∈ s.erase r, A x (act p y) := by
        rw [sum_congr rfl exact_sum,sum_const,smul_eq_mul]
      _ = ∑ y ∈ s.erase r, ∑ x ∈ s, A x (act p y) := sum_comm
      _ ≤ ∑ y ∈ s.erase r, ∑ x, A x (act p y) :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp [h.cols]
  have le := Nat.le_of_mul_le_mul_right sub (Nat.succ_pos d)
  rw [card_erase_of_mem root] at le
  have pos := card_pos.mpr ⟨r,root⟩
  omega

theorem next_edge (h : Regular A (d+1)) (xs : List X) (all : ∀ i, i ∈ xs)
    (p : Path X) {r : X} {f : Frontier X} (root : r ∈ seen f) :
    ∃ x w y, (pick (test A p r f) (f.product xs)).1 = some ((x,w),y) ∧
      (x,w) ∈ f ∧ (y = r ∨ y ∉ seen f) ∧ 0 < A x (act p y) := by
  obtain ⟨i,hi,j,hj⟩ := exit h p root
  obtain ⟨q,hq⟩ := member.mp hi
  have ex : ∃ z ∈ f.product xs, test A p r f z = true :=
    ⟨((i,q),j),List.mem_product.mpr ⟨hq,all j⟩,test_ok.mpr hj⟩
  obtain ⟨⟨⟨x,w⟩,y⟩,e,m,t⟩ := pick_sound _ _ ex
  exact ⟨x,w,y,e,(List.mem_product.mp m).1,test_ok.mp t⟩
end
end SharpFlow.Tests.Ports.Search

