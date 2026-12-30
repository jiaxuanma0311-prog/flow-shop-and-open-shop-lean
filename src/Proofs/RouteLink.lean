import RouteIndexed

namespace SharpFlow
namespace Indexed
variable {A K : Type} [Field K] [DecidableEq K] {d : Indexed A K}
  {n P : ℕ} {a : Choices n P}

structure Describes (d : Indexed A K) (a : Choices n P) : Prop where
  width : d.width = a.B
  window : d.window = a.J
  side : d.left = a.left
  shift : ∀ j i k, (d.signal j i k).shift = a.shift j i k
  power : ∀ j i k, (d.signal j i k).power = a.exp j i k
  point : ∀ j i k, (d.signal j i k).position = a.path j i k

theorem Describes.valid (h : d.Describes a) : d.Valid n P := by
  refine ⟨a.hp,a.hn,?_,?_,?_,?_,?_⟩
  · simpa only [h.width,h.side] using a.left_lt
  · simpa only [h.shift,h.width] using a.shift_lt
  · simpa only [h.power] using a.exp_lt
  · simpa only [h.point,h.window] using a.path_lt
  · simpa only [h.power,h.point] using a.increasing

private theorem same {a b : Choices n P} (w : a.B = b.B) (v : a.J = b.J)
    (l : a.left = b.left) (s : a.shift = b.shift) (e : a.exp = b.exp)
    (p : a.path = b.path) : a = b := by
  cases a
  cases b
  simp only at *
  subst_vars
  rfl

theorem Describes.agree (h : d.Describes a) : d.prepare h.valid = a := by
  refine same h.width h.window h.side ?_ ?_ ?_
  · funext j i k
    simpa only [prepare,stored_eq] using h.shift j i k
  · funext j i k
    simpa only [prepare,stored_eq] using h.power j i k
  · funext j i k
    simpa only [prepare,stored_eq] using h.point j i k

theorem Describes.output (h : d.Describes a) : d.matrix h.valid = a.emit := by
  rw [matrix,h.agree]

end Indexed
end SharpFlow
