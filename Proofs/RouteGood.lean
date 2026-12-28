import RouteMass

namespace SharpFlow
open Finset FlowShop FlowShop.Game
open scoped Classical
noncomputable section
namespace Tests
variable {E X Y H S T : Type} (G : Projection E X Y H S)
abbrev Incoming (y : Y) := {e : E // G.right e = y}
theorem populated (y) : Nonempty (Incoming G y) := by
  obtain ⟨e,h⟩ := G.onto y
  exact ⟨e,h⟩

variable [Fintype E] [Fintype T] [DecidableEq Y]

theorem incoming (y : Y) (f : E → T → Prop) :
    (∑ e, G.inc y e * avg (fun t => ind (f e t))) =
      freq (univ.filter (fun b : Incoming G y × T => f b.1.val b.2)) := by
  letI : Nonempty (Incoming G y) := populated G y
  let F := fun e => avg (fun t => ind (f e t))
  have den : G.deg y = cardR (Incoming G y) := by
    unfold Projection.deg cardR Incoming
    rw [Fintype.card_subtype]
    have h (e) : ind (G.right e = y) = if G.right e = y then 1 else 0 := by
      by_cases h : G.right e = y <;> simp [ind,h]
    simp only [h,sum_boole]
  have eq : ∑ e, G.inc y e * F e =
      avg (fun e : Incoming G y => F e.val) := by
    have h (e) : G.inc y e * F e =
        (if G.right e = y then F e else 0)/cardR (Incoming G y) := by
      unfold Projection.inc
      rw [den]
      by_cases b : G.right e = y <;> simp [ind,b,div_eq_mul_inv,mul_comm]
    simp_rw [h]
    rw [←sum_div,←sum_filter,sum_subtype _ (p:=fun e => G.right e = y) (by simp)]
    rfl
  rw [eq]
  let L := fun b : Incoming G y × T => ind (f b.1.val b.2)
  have h : avg L = avg (fun e : Incoming G y => F e.val) := by
    rw [avg_prod,avg_flip (fun t (e : Incoming G y) => ind (f e.val t))]
  rw [←h]
  simp only [L,avg,cardR,ind,sum_boole,freq]

theorem choose_best {P M : ℕ} {B : Type}
    (mp : 0 < M) (f : ℕ → B → ℕ → Fin M → ℝ)
    (nn : ∀ i v j l, 0 ≤ f i v j l) :
    ∃ best : ℕ → B → ℕ → ℝ, (∀ i v j, 0 ≤ best i v j) ∧
      (∀ i v j l, f i v j l ≤ best i v j) ∧
      ∀ i v, Game.Window.Good (P:=P) (fun j l => f i v j.val l) →
        ∑ j ∈ range P, best i v j ≤ (P:ℝ)/8 := by
  letI : Nonempty (Fin M) := ⟨⟨0,mp⟩⟩
  have choose (i v j) := exists_max_image (univ : Finset (Fin M)) (f i v j) univ_nonempty
  let pick := fun i v j => (choose i v j).choose
  refine ⟨fun i v j => f i v j (pick i v j),fun i v j => nn i v j _,
    fun i v j l => (choose i v j).choose_spec.2 l (mem_univ _),?_⟩
  intro i v good
  rw [← Fin.sum_univ_eq_sum_range]
  exact good (fun j => pick i v j.val)

end Tests
end
end SharpFlow

