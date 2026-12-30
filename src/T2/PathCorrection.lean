import T2.PathReference

namespace FinalT2.Path.Reference
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint FlowShop.CurrentPaths.Joint.Kernel
open FlowShop.ResetKernel Finset Real
noncomputable section
variable {T : ℕ}

theorem corrected_domination (c : Parameters) (t : Clock T) (u : ℕ) (after : t.val < u)
    (p : Law (Story T)) (later : ∀ i, t ≤ (p.read i).out)
    (q : Law (Clock T)) {δ r z : ℝ}
    (raw : 1-(p.map Trace.out).E (bit u) ≤ z)
    (lo : 0 ≤ z) (hi : z ≤ 1) (de : δ ≤ c.η) (re : r ≤ c.ε)
    (err : z - δ*min z (1-z) - r ≤ 1-q.E (bit u)) :
    q.E (bit u) ≤ ((correct c t false p).map Trace.out).E (bit u) := by
  rw [exit_cdf] at raw ⊢
  let w := fun i => (p.read i).out
  have cmp := tilt_reset_domination (y:=w) p.nn p.norm c.lo c.hi c.nn c.cap later
    after raw lo hi (sub_nonneg.mpr (indicator q u).2) de re err
  let g := tilt p c.η c.lo c.hi
  have eq : (fun i => ((correct c t false p).read i).out) =
      output t (preExit w) := by
    funext z
    change (if z.2 then Trace.erase t (g.read z.1) else g.read z.1).out = _
    unfold output
    split <;> rfl
  rw [eq]
  exact (sub_le_sub_iff_left 1).mp cmp

def genClock (A : Finset (ℕ × ℕ)) (P : ℕ) (hp : 2 ≤ P) (port : PortMap)
    (fuel : ℕ) (v : Node) (m : ℕ) : K T := fun t =>
  (draw (Fin (2^(depth P+fuel*freshBits P)))).map fun u =>
    Greedy.run A (traverse P hp port fuel v u.val m) t

theorem gen_forward (A : Finset (ℕ × ℕ)) (P : ℕ) (hp : 2 ≤ P) (port : PortMap)
    (fuel : ℕ) (v : Node) (m : ℕ) : Forward (T:=T) (genClock A P hp port fuel v m) :=
  fun _ _ => Greedy.after _ _ _

theorem ordered_output {R : Type} (ω : Law R) (xs : R → List ℕ) (A : Finset (ℕ × ℕ)) :
    Kernel.Ordered (T:=T) (fun t => ω.map (fun u => Greedy.run A (xs u) t)) := by
  intro j x y xy
  simp only [Law.mapE]
  exact ω.mono (fun i => earlier j (Greedy.sublist A (List.Sublist.refl (xs (ω.read i))) xy))

theorem gen_ordered (A : Finset (ℕ × ℕ)) (P : ℕ) (hp : 2 ≤ P) (port : PortMap)
    (fuel : ℕ) (v : Node) (m : ℕ) : Kernel.Ordered (T:=T) (genClock A P hp port fuel v m) := by
  exact ordered_output (draw (Fin (2^(depth P+fuel*freshBits P)))) (fun u =>
    traverse P hp port fuel v u.val m) A

end
end FinalT2.Path.Reference

