import GameEnergy

namespace FlowShop.Game
open scoped BigOperators
open Classical
noncomputable section

/- A uniform letter passed through a surjective additive map is uniform
   on the target, in particular on the row space W. -/
theorem push_uniform {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Fintype U] [Fintype V] (R : U →+ V) (onto : Function.Surjective R)
    (f : V → ℝ) : avg (fun u => f (R u)) = avg f := by
  let h (u : U) (v : V) := f (R u + v)
  have hu (u : U) : avg (h u) = avg f := by
    unfold h
    simp_rw [add_comm (R u)]
    exact Slice.translate _ _
  have hv (v : V) : avg (fun u => h u v) = avg (fun u => f (R u)) := by
    obtain ⟨a,rfl⟩ := onto v
    unfold h
    simp_rw [←map_add]
    exact Slice.translate a (fun u => f (R u))
  have z := avg_flip h
  simp_rw [hu,hv,avg_const] at z
  exact z.symm
#print axioms push_uniform

end
end FlowShop.Game
