import T2.GameRows
namespace FinalT2.GamePaper.Squared
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 6600
section
variable {E X Y L S J R A Z : Type} [Fintype E] [Nonempty E] [Fintype X]
    [Fintype J] [Nonempty J] [Fintype R] [Nonempty R]
    {G : Projection E X Y L S} (D : G.Decoder R J A Z)
theorem compose {T : ℕ} (t : 0 < T) (h : G.RobustSound (4/(T:ℝ)^2))
    (dec : D.Robust T) : D.compose.RobustSound (9/(T:ℝ)) := by
  intro a f
  let v (r : R) (e : E) (j : J) :=
    ind (D.compose.validHit (j,e,r) (a (r,G.right e)) (f (D.q e r j)))
  let accept (r : R) (e : E) := avg (v r e)
  let s (r : R) (y : Y) := (a (r,y)).2
  choose list cap nn major total using dec f
  have ub (r : R) (e : E) : accept r e ≤ 1 :=
    (avg_mono (fun j => ind_le _)).trans_eq (avg_const _)
  have rows (r : R) (e : E) : accept r e * ind
      (¬ ∃ k, G.validHit e (list (G.left e) k) (s r (G.right e))) ≤ cap (G.left e) r e := by
    by_cases ok : ∃ k, G.validHit e (list (G.left e) k) (s r (G.right e))
    · rw [show ind (¬ ∃ k, G.validHit e (list (G.left e) k) (s r (G.right e))) = 0 by simp [ind,ok],mul_zero]
      exact nn _ _ _
    rw [show ind (¬ ∃ k, G.validHit e (list (G.left e) k) (s r (G.right e))) = 1 by simp [ind,ok],
      mul_one]
    by_cases valid : D.compose.valid (r,G.right e) (a (r,G.right e))
    · refine le_trans (avg_mono ?_)
        (major (G.left e) r e rfl ((a (r,G.right e)).1 e) _ (valid e rfl) ok)
      exact fun _ => ind_mono fun i => i.2
    · refine le_trans (avg_mono ?_) ((avg_const (U:=J) (0:ℝ)).le.trans (nn _ _ _))
      intro j
      change v r e j ≤ 0
      unfold v
      rw [ind, if_neg (fun i => valid i.1)]
  have bad := (avg_mono fun r => avg_mono (rows r)).trans (Projection.Decoder.combine_caps cap _ total)
  have out := G.recovery h list s accept ub bad
  change avg (fun u : J × E × R => v u.2.2 u.2.1 u.1) ≤ _
  rw [avg_prod, avg_prod]
  refine out.trans (le_of_eq ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp;ring


end

variable {V : Type} {M : Bundle} {R A J Z : Type}
  [Fintype A] [Fintype R] [Fintype J] [Fintype Z]
  [Nonempty A] [Nonempty R] [Nonempty J] {u q d : ℕ}
  {φ : (V → Bool) → Bool}

def Strong (φ : (V → Bool) → Bool) (M : Bundle) (t : ℕ) :=
  (Sat φ → M.game.Perfect) ∧ (¬ Sat φ → M.game.RobustSound (4/(t:ℝ)^2))

theorem shrink_value (hu : 16 ≤ u) (dim : d ≤ u^8) (big : (u^2)^8 ≤ q) :
    9 / (↑((u^2)^8):ℝ) + 1 / (↑(u^8):ℝ) + (d:ℝ)/(q:ℝ) ≤ (4/(↑(u^2):ℝ)^2)^2 := by
  have l : u^8 ≤ (u^2)^8 := Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) _
  have hq : 0 < q := lt_of_lt_of_le (by positivity) big
  have div : (d:ℝ)/(q:ℝ) ≤ 1 / (↑(u^8):ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast ((Nat.mul_le_mul_right (u^8) dim).trans
      ((show u^8*u^8=(u^2)^8 by ring).le.trans big))
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9)
    (by positivity : (0:ℝ) < ↑(u^8)) (show (↑(u^8):ℝ) ≤ ↑((u^2)^8) by exact_mod_cast l)
  refine (add_le_add (add_le_add h le_rfl) div).trans ?_
  rw [←add_div,←add_div]
  refine (div_le_div_of_nonneg_right (by norm_num : (9:ℝ)+1+1 ≤ 16)
    (by positivity)).trans (le_of_eq ?_)
  push_cast
  ring

variable [Fact q.Prime] (D : M.game.Decoder R J A Z) (num : A ≃ Fin (Fintype.card A))
  (H : SharpFlow.Tests.Ports.Numbered.Provider) (E : Index (J × M.E × R))

theorem next (hu : 16 ≤ u) (lo : (u^2)^8 ≤ q) (dim : d ≤ u^8)
    (sz : Fintype.card A ≤ q^(d+1)) (old : Strong φ M ((u^2)^8))
    (perfect : D.PerfectDecode) (robust : D.Robust ((u^2)^8)) :
    letI : Nonempty (Fin (8*(u^8))) := ⟨⟨0,by positivity⟩⟩
    Strong φ (lowered D num (step D H E u) q d) (u^2) := by
  letI : Nonempty (Fin (8*(u^8))) := ⟨⟨0,by positivity⟩⟩
  have ht := hu.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  let move := step D H E u
  have cert (y : Z) := graph H (E.fibre D.compose.right y).rank ht
  have perm (y : Z) (k) : Function.Injective (fun z => move y z k) := (cert y).1 k
  have spec (y : Z) := second_moment (move y) (perm y)
    (1 / (↑(u^8):ℝ)) (by positivity) (cert y).2.1
  refine ⟨fun yes => D.compose.reduced_perfect move (code num q d) (D.complete perfect (old.1 yes)),?_⟩
  intro no a b
  change R × M.Y → (M.E → J → A) × M.S at a
  change ((J × M.E × R) × ZMod q) → ZMod q at b
  have decode := compose D (by positivity : 0 < (u^2)^8) (old.2 no) robust
  have h := D.compose.reduced_sound (K:=ZMod q) move (code num q d) decode (by positivity)
    spec (injective num sz) (fun w => Interpolation.small (coefficients num q d w)) a b
  rw [cardR,ZMod.card] at h
  exact le_of_sq_le_sq (h.trans (shrink_value hu dim lo)) (by positivity)

#print axioms next
end FinalT2.GamePaper.Squared
