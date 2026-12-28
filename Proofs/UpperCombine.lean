import UpperColumns
import UpperEarliest

namespace CurrentUpper
open Finset
noncomputable section
variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

abbrev Rows (I R C : Type) := ℕ → (I → ℤ) → Layout I R C

/-- The matrix for each round is built at the positions obtained in earlier rounds.
    There is a single sign per block, shared across all slices. -/
def Run (q : ℕ) (rows : Rows I R C) (x : ℕ → I → ℤ) (s : ℕ → C → Bool) :=
  ∀ j < q, let a := rows j (x (j+1))
           Balanced a (s j) ∧
           x j = shift (x (j+1)) (fun i => s j (a.col i)) (2^j)

theorem cascade (li : Balancer) (rows : Rows I R C) (q : ℕ)
    (legal : ∀ j < q, ∀ y, Legal (rows j y)) (x₀ : I → ℤ) :
    ∃ (x : ℕ → I → ℤ) (s : ℕ → C → Bool), x q = x₀ ∧ Run q rows x s := by
  induction q generalizing x₀ with
  | zero =>
    exact ⟨fun _ => x₀, fun _ _ => false, rfl, fun _ hj => by omega⟩
  | succ n ih =>
    obtain ⟨sign,valid⟩ := one_signing li (legal n (by omega) x₀)
    let y := shift x₀ (fun i => sign ((rows n x₀).col i)) (2^n)
    obtain ⟨x,s,hx,hs⟩ := ih (fun j hj => legal j (by omega)) y
    refine ⟨fun i => if i = n+1 then x₀ else x i,
            fun i => if i = n then sign else s i, by simp, ?_⟩
    intro j hj
    by_cases last : j = n
    · subst j
      simp only [if_pos, if_neg (show n ≠ n+1 by omega),hx]
      exact ⟨valid, rfl⟩
    · simp only [if_neg last,if_neg (show j ≠ n+1 by omega),if_neg (show j+1 ≠ n+1 by omega)]
      exact hs j (by omega)

/- The same completed run satisfies the batch bound for each nominal
    length and machine.  active picks precisely that slice. -/
omit [Fintype R] [Fintype C] [DecidableEq C] in
theorem run_bound {q a : ℕ} (ha : a ≤ q)
    {rows : Rows I R C} {x : ℕ → I → ℤ} {s : ℕ → C → Bool}
    (run : Run q rows x s)
    (active : I → Prop) [DecidablePred active] (c : I → ℝ)
    (nonneg : ∀ i, 0 ≤ c i)
    (total : (∑ i, if active i then c i else 0) ≤ 2^(q-a))
    (index : ∀ j, a ≤ j → j < q →
      let t := rows j (x (j+1))
      t.coeff = c ∧ Indexed t active (x (j+1)) (2^a) (j-a))
    (z : ℤ) :
    (∑ i, if x a i / 2^a = z then (if active i then c i else 0) else 0) ≤ 7129 := by
  let u := fun d => x (d+a)
  let m := fun d i => s (d+a) ((rows (d+a) (x (d+a+1))).col i)
  have ok : ∀ i, 0 ≤ (if active i then c i else (0:ℝ)) := by
    intro i
    split
    · exact nonneg i
    · exact le_rfl
  have rows_ok : ∀ d < q-a, SignedRows (fun i => if active i then c i else 0)
      (u (d+1)) (m d) (2^a) d := by
    intro d hd
    obtain ⟨same,sub⟩ := index (d+a) (by omega) (by omega)
    have bound := signed_rows (run (d+a) (by omega)).1 sub
    rw [same,Nat.add_sub_cancel] at bound
    unfold u
    rw [show d+1+a = d+a+1 by omega]
    exact bound
  have move : ∀ d < q-a, u d = shift (u (d+1)) (m d) (2^d*2^a) := by
    intro d hd
    unfold u
    rw [show d+1+a = d+a+1 by omega,← pow_add]
    exact (run (d+a) (by omega)).2
  have out := row_to_batch (show 0 < (2:ℤ)^a by positivity) (q-a) ok total rows_ok move z
  simpa only [u,zero_add] using out

theorem common_run (li : Balancer) (rows : Rows I R C) (q : ℕ)
    (legal : ∀ j < q, ∀ y, Legal (rows j y)) (x₀ : I → ℤ) :
    ∃ (x : ℕ → I → ℤ) (s : ℕ → C → Bool), x q = x₀ ∧ Run q rows x s ∧
    ∀ a ≤ q, ∀ (active : I → Prop) [DecidablePred active] (c : I → ℝ),
    (∀ i, 0 ≤ c i) →
    (∑ i, if active i then c i else 0) ≤ 2^(q-a) →
    (∀ j, a ≤ j → j < q →
      let t := rows j (x (j+1))
      t.coeff = c ∧ Indexed t active (x (j+1)) (2^a) (j-a)) →
    ∀ z : ℤ, (∑ i, if x a i / 2^a = z then (if active i then c i else 0) else 0) ≤ 7129 := by
  obtain ⟨x,s,orig,run⟩ := cascade li rows q legal x₀
  exact ⟨x,s,orig,run,fun _ ha active _ c nonneg total index z =>
    run_bound ha run active c nonneg total index z⟩

end
end CurrentUpper
