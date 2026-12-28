import JointGrowth
namespace FlowShop.CurrentPaths.Joint.Family
open Finset Seed Kernel Forest Preorder Preorder.Meter
open scoped Classical
noncomputable section
variable {cfg : Config} {U : Type} [Fintype U] [Nonempty U]
    {P j d e n L B : ℕ}

/-- One set of lists works for every table, every head bit string, and every
readability test. Neither shortness nor the clock identity is a premise. -/
theorem generate (hp : 2 ≤ P) (w : width (e+1) < 2*P)
    (fit : n ≤ d) (dep : d ≤ P^2) (room : d ≤ B)
    (layer : Layer cfg (marks (e+1)) U d (L*P) B (Forest.inflation P (e+1) n))
    (η : cfg.η ≤ (2/(P:ℝ)^50)^2/2)
    (err : ∀ k : Fin (2^P.log2), Forest.tail d (j+k.val)+d*(2/(P:ℝ)^50) ≤ 1/60)
    (lo : (L:ℝ)/6 ≤ cap cfg j) (hi : cap cfg j ≤ (L:ℝ)/4) :
    ∃ g : Generator (2^d) L P (Fin (2^P.log2)) (Bits d × U),
      g.c = cfg ∧ g.j = j ∧ g.d = d ∧ g.label = Forest.index d ∧
      g.index = Fin.val ∧ g.block = marks (e+1) ∧
      (∀ k u, Interval 0 (2^d) (g.raw k u)) ∧
      (∀ k, (draw (Bits d × U)).E (fun u => ((g.raw k u).length:ℝ)) ≤ L*(3/10:ℝ)) ∧
      (∀ k, (draw (Bits d × U)).E (fun u => ((g.raw k u).length:ℝ)) ≤
        (L:ℝ)/4*(1+1/(P:ℝ))) ∧
      ∀ H k, Nonempty (g.Alignment H k) := by
  let R := Tree cfg Word (cap cfg j)
  let eligible := fun tr : R =>
    Built d (L*P) U (Forest.inflation P (e+1) n) 0 (2^d) tr
  let out := fun tr : R => if h : eligible tr then Classical.choose h else fun _ => []
  let sel := fun (k : Fin (2^P.log2)) => select cfg (marks (e+1)) j d k.val []
  have valid (k) (b) : eligible (sel k b) :=
    selected layer (le_trans zero_le_one (inflation_ge _ _ _)) room d k.val [] (by simp) b
  let g : Generator (2^d) L P (Fin (2^P.log2)) (Bits d × U) := {
    c := cfg
    block := marks (e+1)
    d := d
    j := j
    index := Fin.val
    label := Forest.index d
    δ := 2/(P:ℝ)^50
    dp := by positivity
    small := η
    err := err
    enough := lo
    raw := fun k z => out (sel k z.1) z.2 }
  have align (k) (H : Finset (ℕ × ℕ)) :=
    g.reachable (W:=width (e+1)) k H (Equiv.refl _) out (fun _ _ => rfl) (by
      intro b
      have hv := valid k b
      have data := Classical.choose_spec hv
      change (draw U).E (fun v => ((out (sel k b) v).length:ℝ)) ≤
        cap cfg j * (1+(width (e+1):ℝ)*(1/(P:ℝ)^110))^d ∧
        ∃ p : K (L*P), Implements (Forest.step d (L*P) H) (sel k b) p ∧
          ∀ f : Clock (L*P) → ℝ, (draw U).E (fun v => f (Greedy.run H (out (sel k b) v) 0)) = (p 0).E f
      simp only [out,dif_pos hv]
      obtain ⟨p,hp',eq⟩ := data.2.2 H
      exact ⟨data.2.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) fit)
        (Forest.positive _ _).le),p,hp',eq 0⟩)
  refine ⟨g,rfl,rfl,rfl,rfl,rfl,rfl,?_,short_from_growth g hp w dep hi
    (fun k => (align k ∅).1),fun k => (align k ∅).1.trans
      (mul_le_mul hi (small_growth hp w dep) (by positivity) (by positivity)),fun H k => (align k H).2⟩
  intro k u
  change Interval 0 (2^d) (out (sel k u.1) u.2)
  rw [show out (sel k u.1) = Classical.choose (valid k u.1) by simp [out,valid]]
  exact (Classical.choose_spec (valid k u.1)).1 u.2
end
end FlowShop.CurrentPaths.Joint.Family
