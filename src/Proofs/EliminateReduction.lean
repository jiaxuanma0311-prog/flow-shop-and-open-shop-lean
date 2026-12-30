import EliminateCNF
import GapDecision
import GapGameChain

namespace SharpFlow.Advice
namespace Eliminate

open FlowShop FlowShop.Compose FlowShop.Game.Projection
open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

/-- Include a dummy variable so the initial projection game has a
nonempty edge set even for a fully fixed query. -/
def predicate (F : Formula) (x v : Bits) (k : ℕ) (z : Fin (k+1) → Bool) : Bool :=
  F.sat x (v ++ List.ofFn (fun i : Fin k => z i.castSucc))

theorem predicate_iff (F : Formula) (x v : Bits) (k : ℕ) :
    Sat (predicate F x v k) ↔ ∃ w : Bits, w.length = k ∧ F.sat x (v++w) = true := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨List.ofFn (fun i : Fin k => z i.castSucc),List.length_ofFn,h⟩
  · rintro ⟨w,rfl,h⟩
    refine ⟨fun j => atBit w j.val,?_⟩
    have key : (fun i : Fin w.length => atBit w i.castSucc.val) = w.get := by
      funext i
      simp [atBit,i.isLt]
    rw [predicate,key,List.ofFn_get]
    exact h

/-- Permitted outputs of the decision program when its input table is
good.  The matrix branch uses an actual schedule, not a claimed optimum. -/
inductive Reply (cutoff : ℕ) (F : Formula) (x v : Bits) (k : ℕ) : Bool → Prop where
  | small (short : (F.input x v k).length ≤ cutoff) :
      Reply cutoff F x v k ((allBits k).any (fun z => F.sat x (v++z)))
  | reject (bad : ¬ Sat (predicate F x v k)) : Reply cutoff F x v k false
  | scheduled {m n P b g p d C : ℕ} {s : Grid} (r : Routes m n P)
      (big : 512 ≤ P) (positive : 0 < p) (ratio : p ≤ d)
      (hm : m ≤ 2^(b*P))
      (param : g ∈ ({height r.matrix m n, Nat.log 2 (variation r.matrix m n + 2),
        Nat.log 2 m} : Finset ℕ))
      (out : Schedule r.matrix s m n C)
      (approx : ∀ u T, Schedule r.matrix u m n T →
        (5*(b+2)*(4*d*512^2))*C ≤ p*(g+1)*T)
      (yes : Sat (predicate F x v k) → Nonempty (Routes.Layout r))
      (no : ¬ Sat (predicate F x v k) → p*P^3*volume m n P < (4*d*512^2)*C) :
      Reply cutoff F x v k (decide ((4*d*512^2)*C ≤ p*P^3*volume m n P))

theorem Reply.correct {cutoff k : ℕ} {F : Formula} {x v : Bits} {result : Bool}
    (h : Reply cutoff F x v k result) :
    result = true ↔ ∃ z : Bits, z.length = k ∧ F.sat x (v++z) = true := by
  cases h with
  | small _ => simp only [List.any_eq_true,allBits_mem]
  | reject bad => rw [← predicate_iff]; simp [bad]
  | @scheduled m n P b g p d C s r _ _ _ hm param _ approx yes no =>
    rw [decide_eq_true_eq,← predicate_iff]
    constructor
    · intro ok
      exact Classical.byContradiction (fun neg => (Nat.not_lt_of_ge ok) (no neg))
    · intro sat
      obtain ⟨z⟩ := yes sat
      obtain ⟨u,hu,le⟩ := z.complete
      have up := (r.common_scale hm g param).2
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 5*(b+2))
      calc
        _ = (5*(b+2)*(4*d*512^2))*C := by rw [← Nat.mul_assoc]
        _ ≤ _ := approx u _ hu
        _ ≤ p*((b+2)*P)*(5*P^2*volume m n P) := Nat.mul_le_mul (Nat.mul_le_mul_left _ up) le
        _ = _ := by ring

/-- A route-based implementation gives the advised algorithm on every
prefix query, including the two families of gate formulas. -/
structure Implements (A : Advised) (cutoff : ℕ) : Prop where
  good : ∀ i, ∃ t, A.valid i t
  runs : ∀ (F : Formula) (x v : Bits) (k : ℕ) (t : Bits),
    A.valid (A.row (F.input x v k).length) t →
    Reply cutoff F x v k (Program.run [] (F.input x v k ++ t)
      (A.decision (F.input x v k).length))

def Implements.spec {A : Advised} {cutoff : ℕ} (h : Implements A cutoff) : A.Spec :=
  ⟨h.good,fun F x v k t g => (h.runs F x v k t g).correct⟩

theorem routes_to_cnf {A : Advised} {cutoff r d : ℕ} (h : Implements A cutoff)
    (B : Budget A d) (H : RowBound A r) :
    ∃ C, ∀ m n : ℕ, ∀ a b c : Cl n → Literal m,
      (decideCNF A h.spec a b c = true ↔ Satisfiable a b c) ∧
      cnfCharge A h.spec a b c ≤ C * (m+n+1)^(2*d+2) := cnf_poly h.spec B H

end Eliminate
end SharpFlow.Advice

