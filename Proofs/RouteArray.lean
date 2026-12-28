import RouteLink
import RouteCompact
namespace SharpFlow.Tests
open FlowShop FlowShop.Game
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 640
variable {E X Y H S I J Ω Z U : Type}
  {t : ℕ} [Fact (t+1).Prime] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
  [DecidableEq Y] [Fintype E] [Nonempty E] [Fintype X] [Fintype Y] 
  (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
  [Fintype Ω] [Nonempty Ω] [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
  (inner : Start G B × Ω → Z → Start G B × Ω)
  (outer : ∀ y, Base G B y × Paths (Start G B × Ω) Z t → U →
    Base G B y × Paths (Start G B × Ω) Z t)
  (f : Family (t+1) Ω)


set_option maxHeartbeats 180000
variable (d : Rows G B) (addr : Option (Slot B.o) → ℕ)
    (hc : ∀ i, d.coords[addr i]? = some i)

/-- The game supplies row coefficients and walks. In particular, no
    value of the test projection has to be tabulated by the caller. -/
def wired : Indexed (Slot (B).o) (ZMod (t+1)) :=
  let job : ℕ → Job G B (Start G B) Ω Z U := index G B
  let point := fun j i r => input G B inner outer (job j) i r
  { width := Fintype.card X + Fintype.card (Slot B.o → ZMod (t+1))
    window := f.size
    layout := ⟨d.coords,addr⟩
    left := fun j i => label (G.left (edge G B outer (job j) i))
    base := fun j i => row G B (base G B outer (job j) i)
    rows := fun j i => d.rows (job j).2.1 (edge G B outer (job j) i)
    probe := fun j i r => row G B (point j i r).1
    tag := Affine.tag
    val := ZMod.val
    stream := fun j i r e => f.point e (point j i r).2 }

include hc in
theorem payload (j i r : ℕ) :
    let job : Job G B (Start G B) Ω Z U := index G B j
    let a := wired G B inner outer f d addr
    (a.layout.applyRows (a.rows j i) (a.probe j i r)).1 =
      delta G B d.linearTest inner outer job i r := by
  intro job a
  have he : a.layout.Correct := hc
  rw [Elimination.Layout.applyRows_spec _ he]
  rfl

include hc in
theorem wired_ok :
    (wired G B inner outer f d addr).Describes (selected G B d.linearTest inner outer f) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩ <;> intro j i r <;>
    simp only [Indexed.signal,(payload G B inner outer f d addr hc j i r)] <;> rfl


end
end SharpFlow.Tests
