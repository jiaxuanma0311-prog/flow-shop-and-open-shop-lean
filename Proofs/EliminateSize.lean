import EliminatePipeline
import EliminateBudget
import GapGameIteration
import RouteMaps

namespace SharpFlow.Advice
namespace Eliminate
open FlowShop FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Tests
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

set_option synthInstance.maxSize 1200

theorem bounded_power {P k c : ℕ} (hp : 0 < P) (h : k^2 ≤ c^2*P) :
    P^k ≤ 2^((8+c^2)*P) := by
  obtain ⟨r,l,u⟩ := dyadic_cover P
  have small : r^2 ≤ 8*P := by
    by_cases hr : 4 ≤ r
    · have v := Moderate.square r hr
      rw [pow_two]
      omega
    · have : 2 ≤ P ∨ r ≤ 2 := by
        by_cases hv : 3 ≤ r
        · have g := Nat.pow_le_pow_right (by decide : 0 < 2) hv
          omega
        · omega
      rcases this with a|a
      · have v := Nat.pow_le_pow_left (show r ≤ 3 by omega) 2
        omega
      · have v := Nat.pow_le_pow_left a 2
        omega
  have rk : r*k ≤ r^2+k^2 := by nlinarith [sq_nonneg ((r:ℤ)-(k:ℤ))]
  calc
    _ ≤ (2^r)^k := Nat.pow_le_pow_left l k
    _ = 2^(r*k) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul];omega)

def factor (z : ℕ) := 1 + 8*z
def cells (z : ℕ) := 2*(factor z)^2 + 3*factor z + 3

theorem width_bound {D n m : ℕ} (z : ℕ) (hd : 1 ≤ D) (hn : n ≤ D^2) (hm : m ≤ D) :
    1 + 4*z*((1+D^2)*n) ≤ factor z*D^4 ∧
    1 + 4*z*(m+D*n) ≤ factor z*D^4 := by
  have d2 : 1 ≤ D^2 := one_le_pow₀ hd
  have d4 : 1 ≤ D^4 := one_le_pow₀ hd
  have sq : (1+D^2)*n ≤ 2*D^4 := calc
    _ ≤ (2*D^2)*D^2 := Nat.mul_le_mul (by omega) hn
    _ = 2*D^4 := by ring
  have small : m+D*n ≤ 2*D^4 := calc
    _ ≤ D+D*D^2 := Nat.add_le_add hm (Nat.mul_le_mul_left _ hn)
    _ = D^1+D^3 := by ring
    _ ≤ D^4+D^4 := Nat.add_le_add
      (Nat.pow_le_pow_right hd (by decide)) (Nat.pow_le_pow_right hd (by decide))
    _ = _ := by ring
  constructor
  · exact (Nat.add_le_add d4 (Nat.mul_le_mul_left (4*z) sq)).trans_eq
      (by unfold factor; ring)
  · exact (Nat.add_le_add d4 (Nat.mul_le_mul_left (4*z) small)).trans_eq
      (by unfold factor; ring)

theorem slot_count {I : Type} [Fintype I] [LinearOrder I] (o : I) :
    Fintype.card (Slot o) ≤ (Fintype.card I)^2 + Fintype.card I := by
  simp only [Slot,Fintype.card_sum]
  apply Nat.add_le_add_right
  exact (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_prod,pow_two])

theorem cell_count {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] (o : I)
    (z D : ℕ) (hd : 1 ≤ D)
    (hi : Fintype.card I ≤ factor z*D^4)
    (hj : Fintype.card J ≤ factor z*D^4) :
    Fintype.card J + 1 + 2*(Fintype.card (Slot o)+1) ≤ cells z * D^8 := by
  have pow : D^4 ≤ D^8 := Nat.pow_le_pow_right hd (by decide)
  have y := Nat.mul_le_mul_left (factor z) pow
  have a := slot_count o
  have b := Nat.pow_le_pow_left hi 2
  rw [mul_pow,← pow_mul,show 4*2=(8:ℕ) by rfl] at b
  have h : 1 ≤ D^8 := one_le_pow₀ hd
  have e : cells z * D^8 = 2*((factor z)^2*D^8) + 3*(factor z*D^8) + 3*D^8 := by
    unfold cells
    ring
  rw [e]
  omega

theorem job_count {E X Y H S I J Ω Z U : Type} {t z D a h c : ℕ}
    [Fact (t+1).Prime] [Fintype E] [Fintype Y] [DecidableEq Y]
    [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype Ω] [Fintype Z] [Fintype U]
    (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
    (hd : 1 ≤ D) (small : D^16 ≤ t+1)
    (hi : Fintype.card I ≤ factor z * D^4)
    (hj : Fintype.card J ≤ factor z * D^4)
    (edge : Fintype.card E ≤ 2^(h*(t+1)))
    (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (degree : Fintype.card Z * Fintype.card U ≤ 2^c) :
    Fintype.card (Job G B (Start G B) Ω Z U) ≤
      2^((h + (8+(cells z)^2) + a + c)*(t+1)) := by
  have b := Nat.pow_le_pow_left (cell_count B.o z D hd hi hj) 2
  rw [mul_pow,← pow_mul,show 8*2=(16:ℕ) by rfl] at b
  have smallPow := bounded_power (Nat.succ_pos _) (b.trans (Nat.mul_le_mul_left _ small))
  have endPow : (Fintype.card Z*Fintype.card U)^t ≤ 2^(c*(t+1)) := by
    rw [pow_mul]
    apply le_trans (Nat.pow_le_pow_left degree _)
    exact Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)
  rw [jobs_standard]
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul edge smallPow)
    seed) endPow) ?_
  simp only [← pow_add,add_mul,le_refl]

/-- Transcript sizes and the linearized row space give a single
exponential job bound without a separate logarithmic dimension input. -/
theorem final_count {t w b z D h N a c : ℕ} [Fact (t+1).Prime]
    {M : Bundle} (B : M.Verifier (t+1) (2*w) b)
    (eq : D = (2*w)^(32*b))
    (legal : ∀ y, ∃ l, M.game.valid y l)
    (ports : M.game.Ports D)
    (hd : 1 ≤ D) (small : D^16 ≤ t+1)
    (size : Fintype.card (Fin (4*z) → M.E) ≤ N^((1+8*h)*(4*z)))
    (hn : N ≤ 2^(t+1))
    {Ω Z U : Type} [Fintype Ω] [Fintype Z] [Fintype U]
    (seed : Fintype.card Ω ≤ 2^(a*(t+1)))
    (deg : Fintype.card Z * Fintype.card U ≤ 2^c)
    [LinearOrder (LocalWires.Tape (4*z) D B.I)]
    [DecidableEq (LocalWires.Readout (4*z) D B.I B.J)]
    [DecidableEq (Fin (4*z) → M.Y)] :
    let G := M.game.parallel (4*z)
    let enc := B.wires.joint ports (4*z) legal
    Fintype.card (Job G enc (Start G enc) Ω Z U) ≤
      2^(((1+8*h)*(4*z)+(8+(cells z)^2)+a+c)*(t+1)) := by
  have hs := width_bound (n:=Fintype.card B.I) (m:=Fintype.card B.J) z hd
    (by simpa only [eq] using B.tape) (by simpa only [eq] using B.index)
  obtain ⟨ti,rj⟩ := LocalWires.dimensions (I:=B.I) (J:=B.J) (4*z) D
  have e := size.trans (Nat.pow_le_pow_left hn _)
  rw [← pow_mul,mul_comm (t+1)] at e
  exact job_count _ _ hd small (ti.le.trans hs.1) (rj.le.trans hs.2) e seed deg

/-- The two searches are parameterized by the same advised algorithm.
The source bounds suffice both for a subpower gate count in the
advice-removal phase and for a polynomial gate count overall. -/
theorem source_cnf {A : Advised} {cutoff c : ℕ}
    (h : Pipeline A cutoff) (B : SourceBounds A c) :
    (∀ k : ℕ, ∃ q₀, ∀ q, q₀ ≤ q → (A.totalCharge h.implements.spec (A.row q))^k ≤ q) ∧
    ∃ C, ∀ m n : ℕ, ∀ a b e : Cl n → Literal m,
      (decideCNF A h.implements.spec a b e = true ↔ Satisfiable a b e) ∧
      cnfCharge A h.implements.spec a b e ≤ C * (m+n+1)^(2*degree c+2) := by
  obtain ⟨_,H⟩ := B.row
  exact ⟨B.subpower _,pipeline_cnf h B.budget H⟩

end Eliminate
end SharpFlow.Advice

