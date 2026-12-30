import GameDecoder

/- Section 3.2. Multiple column blocks, with different slots for
parallel edges, and potentially empty local accepting sets. -/
namespace FinalT2.Linear
open FlowShop.Game
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {K X Y E I J B R S : Type} [Field K]

/-- J labels all non-leading columns on a repeated edge.
B labels columns of all blocks at a left vertex, before selection.
The map own selects the copy of the transcript in the incoming edge's slot. -/
structure Test (K X Y E I J B R S : Type) where
  left : E → X
  right : E → Y
  onto : Function.Surjective right
  circuit : X → Circuit I
  o : I
  block : E → J → B
  own : E → I → J
  pins : E → R → I
  proj : R → J
  label : Y → (R → K) → S

abbrev Coord (I B : Type) := I ⊕ I ⊕ (I × B)
abbrev Data (I B K : Type) := Coord I B → K
def tape (d : Data I B K) (a : I) := d (.inl a)
def rhs (d : Data I B K) (a : I) := d (.inr (.inl a))
def entry (d : Data I B K) (a : I) (b : B) := d (.inr (.inr (a,b)))
namespace Test
variable (G : Test K X Y E I J B R S)

def game : Projection E X Y (I → K) S where
  left := G.left
  right := G.right
  onto := G.onto
  valid x := Valid (G.circuit x) G.o
  proj e z := G.label (G.right e) (z ∘ G.pins e)

def row (d : Data I B K) (e : E) (a : I) := entry d a ∘ G.block e

structure Local (x : X) (d : Data I B K) : Prop where
  lead : tape d G.o = 1
  selfSlot : ∀ e, G.left e = x → ∀ i, G.row d e G.o (G.own e i) = tape d i
  projection : ∀ e, G.left e = x → ∀ q, G.row d e G.o (G.proj q) = tape d (G.pins e q)
  constraints : ∀ e, G.left e = x →
    Checks (G.circuit x) (tape d) (fun i j => G.row d e i (G.own e j))

def Good (x : X) (d : Data I B K) :=
  G.Local x d ∧ Valid (G.circuit x) G.o (tape d)

def residual (d : Data I B K) (e : E) (a : I) (j : J) :=
  G.row d e a j - tape d a * G.row d e G.o j

theorem decode {d : Data I B K} {e : E} (h : G.Local (G.left e) d)
    (rank : ∀ a, G.residual d e a = 0) : G.Good (G.left e) d := by
  have eq : (fun i j => G.row d e i (G.own e j)) = fun i j => tape d i * tape d j := by
    funext i j
    have z := congrFun (rank i) (G.own e j)
    simp only [residual,Pi.zero_apply,h.selfSlot e rfl] at z
    exact sub_eq_zero.mp z
  have checks := h.constraints e rfl
  rw [eq] at checks
  exact ⟨h,h.lead,checks⟩

variable [Fintype J]
def Accept (e : E) (u : Seed K J) (d : Data I B K) :=
  G.Local (G.left e) d ∧
  ∀ a, u.1 * tape d a + dot (G.row d e a) u.2 = -rhs d a

theorem first {d : Data I B K} {e : E} {u : Seed K J} (ok : G.Accept e u d) :
    lin (G.row d e G.o) u = -rhs d G.o := by
  have h := ok.2 G.o
  rw [ok.1.lead,mul_one] at h
  exact h

theorem second {d : Data I B K} {e : E} {u : Seed K J} (ok : G.Accept e u d) (a : I) :
    dot (G.residual d e a) u.2 = -rhs d a + tape d a * rhs d G.o := by
  have eq : dot (G.residual d e a) u.2 =
      dot (G.row d e a) u.2 - tape d a * dot (G.row d e G.o) u.2 := by
    simp [residual,dot,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [eq]
  have h := G.first ok
  unfold lin at h
  linear_combination ok.2 a - tape d a * h

theorem undecodable [Fintype K] [DecidableEq J] {d : Data I B K} {e : E}
    (bad : ¬ G.Good (G.left e) d) :
    avg (fun u => ind (G.Accept e u d)) ≤ 1 / cardR K ^ 2 := by
  by_cases h : G.Local (G.left e) d
  · obtain ⟨a,nz⟩ := not_forall.mp (mt (G.decode h) bad)
    let f (v : J → K) := ind (dot (G.residual d e a) v = -rhs d a + tape d a * rhs d G.o)
    have major (u : Seed K J) :
        ind (G.Accept e u d) ≤ ind (lin (G.row d e G.o) u = -rhs d G.o) * f u.2 := by
      by_cases ok : G.Accept e u d
      · simp [ind,ok,G.first ok,f,G.second ok a]
      · rw [show ind (G.Accept e u d) = 0 by simp [ind,ok]]
        exact mul_nonneg (ind_nn _) (ind_nn _)
    refine le_trans (avg_mono major) (le_of_eq ?_)
    rw [leading _ _ f]
    unfold f
    rw [dot_fiber nz]
    ring
  · have eq (u : Seed K J) : ind (G.Accept e u d) = 0 := by simp [ind,Accept,h]
    simp_rw [eq,avg_const]
    exact one_div_nonneg.mpr (sq_nonneg _)

/-- All blocks at a left vertex are filled once, before an edge is selected. -/
def fill (z : I → K) (cols : B → K) (b : K) : Data I B K
  | .inl i => z i
  | .inr (.inl i) => z i * b
  | .inr (.inr (i,j)) => z i * cols j

theorem rank_one (z : X → I → K) (cols : X → B → K) (bits : Y → J → K)
    (valid : ∀ x, Valid (G.circuit x) G.o (z x))
    (agree : ∀ e j, cols (G.left e) (G.block e j) = bits (G.right e) j)
    (self : ∀ e i, bits (G.right e) (G.own e i) = z (G.left e) i)
    (project : ∀ e q, bits (G.right e) (G.proj q) = z (G.left e) (G.pins e q))
    (e : E) (u : Seed K J) :
    G.Accept e u (fill (z (G.left e)) (cols (G.left e)) (-lin (bits (G.right e)) u)) := by
  let d := fill (z (G.left e)) (cols (G.left e)) (-lin (bits (G.right e)) u)
  have prod (f : E) (hf : G.left f = G.left e) (i j) :
      G.row d f i j = z (G.left e) i * bits (G.right f) j := by
    change z (G.left e) i * cols (G.left e) (G.block f j) = _
    rw [← hf,agree]
  change G.Local (G.left e) d ∧ _
  refine ⟨⟨(valid _).1,?_,?_,?_⟩,?_⟩
  · intro f hf i
    rw [prod f hf,(valid _).1,one_mul,self,hf]
    rfl
  · intro f hf i
    rw [prod f hf,(valid _).1,one_mul,project,hf]
    rfl
  · intro f hf
    simp only [prod f hf,self,hf]
    exact (valid _).2
  · intro i
    change u.1 * z (G.left e) i + dot (G.row d e i) u.2 =
      -(z (G.left e) i * -lin (bits (G.right e)) u)
    simp only [dot,prod e rfl,lin,mul_assoc,← Finset.mul_sum]
    ring

#print axioms undecodable
#print axioms rank_one
end Test
end
end FinalT2.Linear
