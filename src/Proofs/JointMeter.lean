import JointAction
namespace SharpFlow.Advice.Eliminate.Wiring
open FlowShop.Game.Projection.Bundle.Apply
open Traversal Sampling.Flexible.Tagged
open Literature Closing Closing.FromSAT Closing.Codec
open SharpFlow.Tests.Ports.Numbered CheckWork
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4800
set_option exponentiation.threshold 6000

theorem split_tag {s u : Bits} {n : ℕ} (found : Codec.count s = some (n,u)) :
    s.length = n + 1 + u.length := by
  induction s generalizing n with
  | nil => simp [Codec.count] at found
  | cons b s ih =>
    cases b with
    | false =>
      simp only [Codec.count,Option.some.injEq,Prod.mk.injEq] at found
      simp [found.1.symm,found.2]
      omega
    | true =>
      rw [Codec.count] at found
      obtain ⟨⟨i,t⟩,h,e⟩ := Option.map_eq_some_iff.mp found
      simp only [Prod.mk.injEq] at e
      rw [e.2] at h
      rw [List.length_cons,ih h]
      omega

def overheadTag (i n : ℕ) :=
  32*(n+2)^2+rowCost i+lengthTime dX i+lengthTime dY i+
    lengthTime dX (Prime.Search.rowIndex i)

theorem overhead_small : Small (fun i => overheadTag i i) := by
  exact (((((Small.const 32).mul (Small.par.pow 2)).add row_work).add
    (length_small dX)).add (length_small dY)).add (subst_small (length_small dX) row_small)

variable {p : Parameters} {a z c : ℕ} {A : Algorithm} {R : Quote.Solver}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {D : Work.Provider p} (Q : Work.Build.Tables D)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

def meter (d L : ℕ) (R : Quote.Solver) (s : Bits) :=
  match s with
  | [] => 1
  | tag::xs =>
    match Codec.count xs with
    | none => 32*(s.length+2)^2
    | some (i,u) =>
      overheadTag i s.length +
      if tag then
        if u.length = numX i + numY i then
          time verifier i (u.take (numX i)) (u.drop (numX i))
        else 0
      else
        if u.length = i + numX (Prime.Search.rowIndex i) then
          (decideRow H Q ds ok hz d L R i (u.take i) (u.drop i)).2
        else 0

theorem small_at {g : ℕ → ℕ} (h : Small g) :
    ∃ e, ∀ n i, i ≤ n → g i ≤ (n+2)^e := by
  obtain ⟨e,fee⟩ := h
  exact ⟨e,fun _ i le => (fee i).trans (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) e)⟩

def envelope (B e f k n : ℕ) :=
  32*(n+2)^2+(n+2)^e + ((n+2)^f + (4*n+7+2^B*(4*B+5)+(n+2)^k))

theorem envelope_small (B e f k : ℕ) : Small (envelope B e f k) := by
  have v : Small (fun n => n) := Small.par.mono (fun _ => by omega)
  exact (((Small.const 32).mul (Small.par.pow 2)).add (Small.par.pow e)).add
    ((Small.par.pow f).add (((((Small.const 4).mul v).add (Small.const 7)).add
      (Small.const (2^B*(4*B+5)))).add (Small.par.pow k)))

theorem calls (matched : Quote.Matches R A) (fast : Quote.Timed R c) (L : ℕ) :
    ∃ e, ∀ d s, meter H Q ds ok hz d L R s ≤ (s.length+2)^e := by
  obtain ⟨e,tagCost⟩ := small_at overhead_small
  obtain ⟨f,checkCost⟩ := small_at CheckWork.budget_small
  obtain ⟨k,mainCost⟩ := small_at (allowance_small H D a z c)
  let B := cutoff p a z L
  obtain ⟨b,lim⟩ := envelope_small B e f k
  refine ⟨b,fun d s => le_trans ?_ (lim s.length)⟩
  unfold envelope
  cases s with
  | nil => exact (show 1 ≤ 32*(0+2)^2 by decide).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | cons tag xs =>
    rw [meter]
    cases h : Codec.count xs with
    | none => exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    | some pair =>
      obtain ⟨i,u⟩ := pair
      have len := split_tag h
      let n := (tag::xs).length
      have len' : i ≤ n ∧ u.length ≤ n := by unfold n;rw [List.length_cons];omega
      apply Nat.add_le_add
      · have base := tagCost n i len'.1
        dsimp only [overheadTag] at base ⊢
        unfold n at base
        omega
      cases tag with
      | true =>
        simp only [↓reduceIte]
        split
        · rename_i eq
          apply le_trans _ (Nat.le_add_right _ _)
          apply le_trans _ (checkCost n i len'.1)
          have t := CheckWork.time_le verifier i (u.take (numX i)) (u.drop (numX i))
          rw [←List.length_append,List.take_append_drop,eq] at t
          exact t.trans (Nat.le_add_left _ _)
        · exact Nat.zero_le _
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        split
        · have fee := (row_bound H Q ds ok hz matched fast d L i (u.take i) (u.drop i)).2
          rw [←List.length_append,List.take_append_drop] at fee
          apply le_trans _ (Nat.le_add_left _ _)
          exact fee.trans (Nat.add_le_add
            (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.mul_le_mul_left 4 len'.2) _) _) (mainCost n i len'.1))
        · exact Nat.zero_le _

end
end SharpFlow.Advice.Eliminate.Wiring
