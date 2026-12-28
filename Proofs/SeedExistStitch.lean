import SeedExistTracking

namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Seed.Existence Kernel ScanLaw
open scoped Classical
noncomputable section
namespace Meter
variable {A C U V R : Type} {T : ℕ}

variable [Fintype U] [Nonempty U] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]
    [Fintype A] [Nonempty A]

/-- A fixed book produces an actual list on each pair of seeds. Its raw
    length and its law for every clock test are certified simultaneously. -/
theorem stitch_raw {P d h : ℕ} {cfg : Config} {X : Type}
    (H : Finset (ℕ × ℕ)) (hp : 2 ≤ P)
    (w : width d < 2*P) (sz : 4^d ≤ P^4)
    (η : 1/(P:ℝ)^100 ≤ cfg.η)
    (port : U → V → U) (perm : ∀ v, Function.Bijective (fun u => port u v))
    (mix : mixes port (1/(P:ℝ)^300)) (table : R → ℕ → A × V)
    (rows : good table (width d) (P^500) (1/(P:ℝ)^110))
    {step : X → Clock T → Clock T} {l s : ℝ}
    {L : Tree cfg X l} {D : Tree cfg X s} {p q : K T}
    (split : (1+2*cfg.β)*l = s) (left : Implements step L p) (right : Implements step D q)
    (xs : Book A (Stack d) U T) (x : Stack d)
    (verify : Verified xs d (Kernel.split cfg p q) s ((1+width d*(1/(P:ℝ)^110))^h))
    (tracks : tracksAll H xs) :
    let out := fun z : U × R => raw (annotate xs) port (table z.2) z.1 xs.length x
    (draw (U × R)).E (fun z => ((out z).length:ℝ)) ≤ s*(1+width d*(1/(P:ℝ)^110))^(h+1) ∧
    ∃ k : K T, Implements step (.node split true L D) k ∧
      ∀ t (f : Clock T → ℝ), (draw (U × R)).E (fun z => f (Greedy.run H (out z) t)) =
        (k t).E f := by
  intro out
  have cs : Fintype.card (Stack d) ≤ P^4 := (card d).trans_le sz
  have fits := control_size hp cs
  constructor
  · have two : 2 ≤ P^110+1 := by have := Nat.one_le_pow 110 P (by omega); omega
    have small := (Nat.mul_le_mul_left _ two).trans fits
    unfold out
    rw [drawE,mean_product,mean_commute]
    exact verify.length x port perm table (by positivity) small rows
  let tape := xs.map Cell.gate
  let a := asBlock tape 0
  have ad : ∀ n i z u t, t ≤ a.clock n i z u t := fun n => (gateAt tape n).adv
  have eq : ∀ cut t, t < cut → value (target a cut) id xs.length x t =
      (Kernel.split cfg p q t).E (bit cut.val) := by
    simpa only [List.length_map,tape] using compiled_value tape verify.law 0 x
  have len := verify.len
  refine ⟨generated a port table xs.length x,?_,align_block H xs tracks port table x⟩
  rw [←len] at rows w
  exact ScanLaw.join a port table split left right ad _ x mix (by positivity) (grid_error hp)
    (by positivity) fits rows ((scan_error hp w).trans η) eq

#print axioms stitch_raw

end Meter
end
end FlowShop.CurrentPaths.Joint.Preorder
