import GapGameCode

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable {U R : Type} [Fintype U] [Nonempty U] [Fintype R] [Nonempty R]

/-- Mean-zero spectral bound and permutation ports suffice for the raw
    second-moment inequality used in degree reduction. -/
theorem second_moment (step : U → R → U)
    (perm : ∀ r, Function.Injective (fun i => step i r))
    (δ : ℝ) (nn : 0 ≤ δ)
    (gap : ∀ f : U → ℝ, avg f = 0 →
      avg (fun i => avg (fun r => f (step i r)) ^ 2) ≤ δ * avg (fun i => f i ^2))
    (f : U → ℝ) :
    avg (fun i => avg (fun r => f (step i r)) ^ 2) ≤
      avg f ^ 2 + δ * avg (fun i => f i ^2) := by
  let g (i : U) := avg (fun r => f (step i r))
  have gm : avg g = avg f := by
    have h (r : R) : avg (fun i => f (step i r)) = avg f := by
      unfold avg
      exact congrArg (fun x : ℝ => x / cardR U)
        (Equiv.sum_comp (Equiv.ofBijective (fun i => step i r)
          ⟨perm r,Finite.surjective_of_injective (perm r)⟩) f)
    unfold g
    rw [avg_flip]
    simp_rw [h,avg_const]
  have var (v : U → ℝ) (mv : avg v = avg f) :
      avg (fun i => (v i - avg f)^2) = avg (fun i => (v i)^2) - (avg f)^2 := by
    have h (i : U) : (v i - avg f)^2 = v i ^ 2 - (2*avg f) * v i + (avg f)^2 := by ring
    simp_rw [h,avg_add,avg_sub,avg_mul,avg_const,mv]
    ring
  have h := gap (fun i => f i - avg f) (by rw [avg_sub,avg_const,sub_self])
  simp_rw [avg_sub,avg_const] at h
  change avg (fun i => (g i - avg f)^2) ≤ _ at h
  rw [var g gm,var f rfl] at h
  change avg (fun i => g i ^ 2) ≤ _
  linarith [mul_nonneg nn (sq_nonneg (avg f))]

variable {V A Z : Type} {φ : (V → Bool) → Bool} {u b d q h top : ℕ} {G}
    [Fintype V] [Fintype E] [Nonempty E] [Fintype X] [Fintype J] [Nonempty J]
    [Fintype A] [Nonempty A] [Fintype Z] [Fact q.Prime]

abbrev Port (u : ℕ) := Fin (8*(u^8)^2)

theorem Bounded.reduce (old : Bounded φ G top (u^8) b h)
    (D : G.Decoder R J A Z) (good : D.PerfectDecode) (dec : D.Robust (u^8))
    (step : ∀ y, D.compose.Incoming y → Port u → D.compose.Incoming y)
    (perm : ∀ y r, Function.Injective (fun i => step y i r))
    (gap : ∀ y (f : D.compose.Incoming y → ℝ), avg f = 0 →
      avg (fun i => avg (fun r => f (step y i r)) ^ 2) ≤
        1 / ((u:ℝ)^8)^2 * avg (fun i => f i ^2))
    (hu : 16 ≤ u) (ds : d + 4 ≤ u ^ 4)
    (c : Interpolation.Codebook A (ZMod q) d)
    (queries : Fintype.card J ≤ (u^8)^b)
    (seeds : Fintype.card R ≤ u^h) (exp : 25 + 8*b ≤ 6*h)
    (pr : u^8 ≤ q) (limit : q < 2*u^8) :
    letI : Nonempty (Port u) := ⟨⟨0, by positivity⟩⟩
    Bounded φ (D.compose.reduced step c.code) top u b h := by
  have p : 0 < u := by omega
  letI : Nonempty (Port u) := ⟨⟨0, by positivity⟩⟩
  have ps : Fintype.card (Port u) = 8 * u^16 := by rw [Fintype.card_fin,←pow_mul]
  have dg : Fintype.card (Port u) ≤ u^24 := by
    rw [ps,show 24 = 8 + 16 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by omega : 8 ≤ u) (Nat.le_self_pow (by decide) u))
  have fact : Fintype.card (Port u) * Fintype.card (ZMod q) ≤ u^25 := by
    rw [ps,ZMod.card]
    calc
      8 * u^16 * q ≤ 8 * u^16 * (2*u^8) := Nat.mul_le_mul_left _ limit.le
      _ = 16 * u^24 := by ring
      _ ≤ u * u^24 := Nat.mul_le_mul_right _ hu
      _ = u^25 := by ring
  have spec (y : Z) := second_moment (step y) (perm y) (1 / ((u:ℝ)^8)^2) (by positivity) (gap y)
  have r : G.Round u D step c.code d := by
    refine ⟨p,good,dec,spec,c.inj,c.short,ds,?_⟩
    rw [cardR,ZMod.card]
    exact_mod_cast pr
  exact old.advance r perm queries dg fact seeds exp

#print axioms Bounded.reduce

end
end FlowShop.Game.Projection
