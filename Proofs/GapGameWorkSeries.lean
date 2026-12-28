import GapGameWorkCharge
namespace FlowShop.Game.Projection.Bundle.Apply.Work
open Classical
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {M : Bundle} {u a h C k top N : ℕ} {V : Type} [Fintype V]
    {φ : (V → Bool) → Bool} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)

def perStep (N a : ℕ) :=
  let m := cap N a (overhead a p.A)
  allowance H D.constant D.exponent m + 4*m^2

def total (N a : ℕ) := N^8 * perStep H D N a

theorem polynomial_total (a : ℕ) :
    ∃ R : Polynomial ℕ, ∀ N, total H D N a = R.eval N := by
  obtain ⟨R,r⟩ := polynomial H D.constant D.exponent a (overhead a p.A)
  let A := (Polynomial.X + 1 : Polynomial ℕ)^(1+8*(overhead a p.A)+240*a)
  refine ⟨R + Polynomial.X^8*(Polynomial.C (4:ℕ)*A^2),fun N => ?_⟩
  simp only [total,perStep,A,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,←r,envelope,Nat.mul_add]
  rfl

def Index.any (X : Type) [Fintype X] : Index X :=
  (Index.fin (Fintype.card X)).via (Fintype.equivFin X).symm

def Order.any (M : Bundle) : Order M := ⟨Index.any _,Index.any _,Index.any _⟩

/-- A trace records the actual per-step bills. It ties the choice of
    each next game to the local FHY constructor at the preceding scale. -/
inductive Trace (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)
    (a : ℕ) (root : Bundle) (top : ℕ) : ℕ → Bundle → List ℕ → Prop where
  | start : Trace H D a root top top root []
  | push {u : ℕ} {M : Bundle} {l : List ℕ} {P : Tight M (u^8) a}
      (prev : Trace H D a root top (u^8) M l)
      (b : Batch P) (ok : p.Fits a) (large : minimum p a ≤ u) :
      Trace H D a root top u ((b.round (atScale D ok large P) H ok.1 (available large).1 (step_size large)).nextGame H (available large).1)
        ((b.round (atScale D ok large P) H ok.1 (available large).1 (step_size large)).due H :: l)

theorem stages (ok : p.Fits a) (large : minimum p a ≤ u) (n : ℕ)
    (init : Maintained M (u^(8^n)) a)
    (old : Bounded φ M.game top (u^(8^n)) a (overhead a p.A))
    (high : top ≤ N^8) (hs : u^(8^n) ≤ top) (base : Fintype.card V ≤ N) :
    ∃ (out : Bundle) (bills : List ℕ),
      Trace H D a M (u^(8^n)) u out bills ∧
      Maintained out u a ∧ Bounded φ out.game top u a (overhead a p.A) ∧
      bills.length = n ∧ ∀ bill ∈ bills, bill ≤ perStep H D N a := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at init old ⊢
    exact ⟨M,[],.start,init,old,rfl,by simp⟩
  | succ n ih =>
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    have hu := (available large).1
    rw [pow_succ',pow_mul] at init old hs ⊢
    obtain ⟨mid,l,path,⟨cov,⟨P⟩⟩,done,len,paid⟩ := ih big init old hs
    obtain ⟨b⟩ := Batch.exists_at P (available large).2.1 ok.1 (Order.any mid) (Index.any _) cov
    let q := b.round (atScale D ok large P) H ok.1 hu (step_size large)
    have t : u^8 ≤ top := (Nat.le_self_pow (by positivity : (8:ℕ)^n ≠ 0) _).trans hs
    obtain ⟨next,chain,bound⟩ := q.advance H hu ok.1 cov done (enough ok.1) high t base
    refine ⟨q.nextGame H hu,q.due H::l,.push path b ok large,next,chain,
      by simp [len],?_⟩
    intro j e
    rcases List.mem_cons.mp e with rfl|e
    · exact bound
    · exact paid j e

end
end FlowShop.Game.Projection.Bundle.Apply.Work

