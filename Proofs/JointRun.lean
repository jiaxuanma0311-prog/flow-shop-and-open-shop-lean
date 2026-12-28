import JointLaw
namespace FlowShop.CurrentPaths.Joint
open Finset
noncomputable section

abbrev Clock (T : ℕ) := Fin (T+2)
structure Tick (X : Type) (T : ℕ) where
  x : X
  a : Clock T
  b : Clock T
structure Trace (X : Type) (T : ℕ) where
  out : Clock T
  gross : ℝ
  book : List (Tick X T)

structure Config where
  β : ℝ
  lo : 0 ≤ β
  hi : β ≤ 1/2
  η : ℝ
  nn : 0 ≤ η
  cap : η ≤ 1

variable {X : Type} {T : ℕ}
namespace Trace
def append (u v : Trace X T) : Trace X T :=
  ⟨v.out,u.gross+v.gross,u.book ++ v.book⟩
def erase (t : Clock T) (u : Trace X T) : Trace X T := ⟨t,u.gross,[]⟩
def seq (p : Law (Trace X T)) (q : Clock T → Law (Trace X T)) :=
  p.bind fun u => (q u.out).map (append u)
def branch (c : Config) (t : Clock T) (p : Law (Trace X T))
    (q : Clock T → Law (Trace X T)) : Law (Trace X T) :=
  Law.fork c.β c.lo c.hi p (q t) (seq p q)
def correct (c : Config) (flag : Bool) (t : Clock T) (p : Law (Trace X T)) :=
  if flag then p.trim out (erase t) c.η c.nn c.cap else p
theorem seqE (p : Law (Trace X T)) (q : Clock T → Law (Trace X T)) (f : Trace X T → ℝ) :
    (seq p q).E f = p.E (fun u => (q u.out).E (fun v => f (append u v))) := by
  rw [seq,Law.bindE]
  rfl
def size (u : Trace X T) : ℝ := u.book.length
def lost (u : Trace X T) : ℝ := u.gross - u.size
def count (f : Tick X T → ℝ) (u : Trace X T) : ℝ := (u.book.map f).sum
theorem additive (p : Law (Trace X T)) (q : Clock T → Law (Trace X T))
    (f : Trace X T → ℝ) (hf : ∀ u v, f (append u v) = f u + f v) :
    (seq p q).E f = p.E f + p.E (fun u => (q u.out).E f) := by
  simp only [seqE,hf,Law.plus,Law.constE]
theorem count_add (f : Tick X T → ℝ) (u v : Trace X T) :
    count f (append u v) = count f u + count f v := by simp [count,append]
theorem lost_add (u v : Trace X T) : lost (append u v) = lost u + lost v := by
  simp [lost,size,append]; ring
def cover (a b : Clock T) (j : ℕ) : ℝ := if a.val ≤ j ∧ j < b.val then 1 else 0
def occ (j : ℕ) (e : Tick X T) : ℝ := cover e.a e.b j

structure Valid (step : X → Clock T → Clock T) (t : Clock T) (u : Trace X T) : Prop where
  later : t ≤ u.out
  bounded : u.size ≤ u.gross
  tick : ∀ e ∈ u.book, t ≤ e.a ∧ e.b = step e.x e.a ∧ e.b ≤ u.out
  occupancy : ∀ j, u.count (occ j) = cover t u.out j

variable {step : X → Clock T → Clock T} {t : Clock T} {u v : Trace X T}
theorem Valid.appended (hu : Valid step t u) (hv : Valid step u.out v) :
    Valid step t (append u v) := by
  refine ⟨hu.later.trans hv.later,?_,?_,?_⟩
  · simpa [size,append] using add_le_add hu.bounded hv.bounded
  · intro e he
    rcases List.mem_append.mp he with h|h
    · obtain ⟨a,b,d⟩ := hu.tick e h
      exact ⟨a,b,d.trans hv.later⟩
    · obtain ⟨a,b,d⟩ := hv.tick e h
      exact ⟨hu.later.trans a,b,d⟩
  · intro j
    rw [count_add,hu.occupancy,hv.occupancy]
    change _ = cover t v.out j
    have a : t.val ≤ u.out.val := hu.later
    have b : u.out.val ≤ v.out.val := hv.later
    unfold cover
    split_ifs <;> first | norm_num1; done | omega

theorem Valid.reset (hu : Valid step t u) : Valid step t (erase t u) := by
  have z : 0 ≤ u.gross := le_trans (by simp [size]) hu.bounded
  exact ⟨le_rfl,by simpa [size,erase],by simp [erase],by simp [erase,count,cover]; intro j; split <;> first | rfl | omega⟩

def ValidLaw (step : X → Clock T → Clock T) (t : Clock T) (p : Law (Trace X T)) :=
  ∀ i, Valid step t (p.read i)
theorem valid_branch (c : Config) (p : Law (Trace X T)) (q : Clock T → Law (Trace X T))
    (hp : ValidLaw step t p) (hq : ∀ a, ValidLaw step a (q a)) :
    ValidLaw step t (branch c t p q) := by
  rintro (i|i|⟨i,j⟩)
  · exact hp i
  · exact hq t i
  · exact (hp i).appended (hq _ j)
theorem valid_correct (c : Config) (flag : Bool) (p : Law (Trace X T))
    (hp : ValidLaw step t p) : ValidLaw step t (correct c flag t p) := by
  cases flag
  · exact hp
  · rintro ⟨z,h⟩
    cases h
    · exact hp z
    · exact (hp z).reset
end Trace

/-- A terminal carries the actual suffix law. A cutoff keeps the
conditional budget of the deferred continuation as uncredited mass. -/
inductive Tree (c : Config) (X : Type) : ℝ → Type 1
  | leaf : Law X → Tree c X 1
  | cut {s : ℝ} : 0 < s → Tree c X s
  | node {l s : ℝ} : (1+2*c.β)*l = s → Bool → Tree c X l → Tree c X s → Tree c X s

namespace Tree
open Trace
variable {s : ℝ} {c : Config}

def run (step : X → Clock T → Clock T) : {s : ℝ} → Tree c X s → Clock T → Law (Trace X T)
  | _, .leaf p, t => p.map fun x => ⟨step x t, 1, [⟨x,t,step x t⟩]⟩
  | s, .cut _, t => Law.pt ⟨t,s,[]⟩
  | _, .node _ flag a b, t =>
    correct c flag t (branch c t (run step a t) (run step b))

theorem positive (tr : Tree c X s) : 0 < s := by
  induction tr with
  | leaf => norm_num
  | cut h => exact h
  | node _ _ _ _ _ hr => exact hr

theorem valid (step : X → Clock T → Clock T) (adv : ∀ x t, t ≤ step x t)
    (tr : Tree c X s) (t : Clock T) : ValidLaw step t (run step tr t) := by
  induction tr generalizing t with
  | leaf p =>
    rw [run]
    intro i
    refine ⟨adv (p.read i) t,?_,?_,?_⟩
    · simp [Law.map,size]
    · simp [Law.map]
    · simp [Law.map,count,occ]
  | cut h =>
    rw [run]
    intro i
    refine ⟨le_rfl,?_,?_,?_⟩
    · simpa [Law.pt,size] using h.le
    · simp [Law.pt]
    · simp [Law.pt,count,cover]; intro j; split <;> first | rfl | omega
  | node _ flag a b ha hb =>
    rw [run]
    exact valid_correct c flag _ (valid_branch c _ _ (ha t) hb)
end Tree
end
end FlowShop.CurrentPaths.Joint

