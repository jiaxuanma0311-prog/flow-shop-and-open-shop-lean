import RouteMatchingSafe
import RouteMatchingBudget
namespace SharpFlow.Tests.Ports.Numbered.Safe
open MatrixWork SharpFlow.Advice.Eliminate
set_option maxHeartbeats 220000

/-- One pass over the finitely accessible part of the input. The
    charge reserves four triple array accesses per slot (presence,
    range and the adjacent comparison), creation and scanning of the
    index lists, arithmetic and terminal tests. Even recomputing the
    power 4^(P-e) at a slot takes at most P multiplications. -/
def layerCost (P N e : ℕ) :=
  128*(P+1)*(N+1)*(Window.lengthAt P e+1)

def charge (P N : ℕ) :=
  64*(P+1) + ((List.finRange P).map fun e => layerCost P N e.val).sum

def run (P N J : ℕ) (a : PathTable) := (read P N J a,charge P N)

def degree (s : ℕ) := 11 + 4*(s+1)*4

variable {P N J s q : ℕ} {a : PathTable}

theorem linear_pass (lengths : ∀ e, e < P → Window.lengthAt P e ≤ J) :
    charge P N ≤ 64*(P+1) + P*(128*(P+1)*(N+1)*(J+1)) := by
  unfold charge
  apply Nat.add_le_add_left
  have h := ((List.finRange P).map (fun e => layerCost P N e.val)).sum_le_card_nsmul
    (128*(P+1)*(N+1)*(J+1)) (by
      intro x hx
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (lengths _ e.isLt)))
  simpa using h

theorem polynomial (prime : P = Prime.row q+2) (seeds : N ≤ 2^(s*P))
    (labels : J ≤ 2^(s*P)) (lengths : ∀ e, e < P → Window.lengthAt P e ≤ J) :
    charge P N ≤ (q+2)^degree s := by
  let B := (q+2)^(4*(s+1))
  have pos : 1 ≤ B := Nat.pow_pos (by omega)
  have high : P ≤ B := by
    have h : P ≤ 2^(1*P) := by simpa using (Nat.lt_two_pow_self.le : P ≤ 2^P)
    exact (from_prime prime h).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have n : N ≤ B := (from_prime prime seeds).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have j : J ≤ B := (from_prime prime labels).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have layer : 128*(P+1)*(N+1)*(J+1) ≤ 1024*B^3 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 128
      (show P+1 ≤ 2*B by omega)) (show N+1 ≤ 2*B by omega)) (show J+1 ≤ 2*B by omega)).trans_eq
    ring
  have passes : P*(128*(P+1)*(N+1)*(J+1)) ≤ 1024*B^4 :=
    (Nat.mul_le_mul high layer).trans_eq (by ring)
  have init : 64*(P+1) ≤ 128*B^4 := by
    have := Nat.le_self_pow (show 4 ≠ 0 by decide) B
    omega
  rw [degree,pow_add,pow_mul (q+2) (4*(s+1)) 4]
  apply le_trans _ (Nat.mul_le_mul_right (B^4) (show 2048 ≤ (q+2)^11 from
    Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 11))
  have := linear_pass (N:=N) lengths
  omega

/-- The work bound holds on any table, without a promise of valid
    advice. The conditional part is used only in the correctness proof. -/
theorem checked (prime : P = Prime.row q+2) (seeds : N ≤ 2^(s*P))
    (labels : J ≤ 2^(s*P)) (lengths : ∀ e, e < P → Window.lengthAt P e ≤ J)
    (a : PathTable) :
    (run P N J a).2 ≤ (q+2)^degree s ∧
    ((run P N J a).1 = none ↔ ¬ ∃ f : Family P (Fin N), f.size = J ∧ Realizes a f) ∧
    ∀ (f : Family P (Fin N)) (p d : ℕ), f.size = J → Realizes a f →
      (∀ e, e < P → Window.PathBound (f.path e) p d J P) →
      ∃ g : Family P (Fin N), (run P N J a).1 = some g ∧ g.size = J ∧
        (∀ e, e < P → g.path e = f.path e) ∧
        ∀ e, e < P → Window.PathBound (g.path e) p d g.size P :=
  ⟨polynomial prime seeds labels lengths,none_iff,fun _ _ _ size ok paths =>
    transfer size ok paths⟩

end SharpFlow.Tests.Ports.Numbered.Safe

#print axioms SharpFlow.Tests.Ports.Numbered.Safe.checked

