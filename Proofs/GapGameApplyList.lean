import GapGameApplyLocal
namespace FlowShop.Game.Projection.Bundle.Apply
open Classical
noncomputable section
variable {M : Bundle} {T a n A : ℕ} {P : Tight M T a} {D : Deck n A}

private theorem counted (x : M.X) (f : M.E → ℝ) :
    (∑ e, ind (M.game.left e = x) * f e) =
      (∑ e : Tight.Old M x, f e) := by
  have h : ∀ e : M.E, e ∈ Finset.univ.filter (fun e => M.game.left e = x) ↔
      M.game.left e = x := by simp
  rw [←Finset.sum_subtype _ h f,Finset.sum_filter]
  simp [ind,ite_mul]

theorem cap_total (x : M.X) (live : Nonempty (Tight.Old M x))
    (charge : D.R → P.Position x → ℝ)
    (avg_bound : avg (fun ρ => avg (charge ρ)) ≤ 1/(T:ℝ)) :
    (avg (fun s : P.I × D.R => ∑ e, ind (M.game.left e = x) *
      (if he : M.game.left e = x then charge s.2 (⟨e,he⟩,s.1) else 0)) ≤
        (∑ e, ind (M.game.left e = x)) * (1/(T:ℝ))) := by
  have count : (∑ e, ind (M.game.left e = x)) = cardR (Tight.Old M x) := by
    simpa [cardR] using counted (M:=M) x (fun _ => 1)
  have step (ρ : D.R) (i : P.I) :
      (∑ e, ind (M.game.left e = x) *
        (if he : M.game.left e = x then charge ρ (⟨e,he⟩,i) else 0)) =
      cardR (Tight.Old M x) * avg (fun e : Tight.Old M x => charge ρ (e,i)) := by
    rw [counted x,avg,mul_div_cancel₀ _ (card_pos _).ne']
    exact Finset.sum_congr rfl (fun e _ => dif_pos e.property)
  rw [avg_prod,count]
  simp_rw [step,avg_mul]
  refine mul_le_mul_of_nonneg_left ?_ (card_pos _).le
  simp_rw [avg_prod (charge _)] at avg_bound
  exact avg_bound

namespace Checks
variable (L : Checks P D)

theorem sound (cov : Covered M) : P.toCompact.localList L.decoder T := by
  intro f x
  obtain ⟨Y,c,valid,nn,bad,total⟩ := (L x).robust (L.fill f x)
  let list (l : Fin (2*T)) : M.E → M.S :=
    match Y l with
    | some w => P.underlying x w
    | none => fun _ => Classical.arbitrary M.S
  let cap (s : Seed P D) (e : M.E) :=
    if he : M.game.left e = x then c s.2 (⟨e,he⟩,s.1) else 0
  refine ⟨list,cap,?_,?_,cap_total (P:=P) (D:=D) x (cov x) c total⟩
  · intro s e
    unfold cap
    split
    · exact nn _ _
    · exact le_rfl
  · rintro ⟨i,ρ⟩ e he row s decoded notListed
    rw [L.symbol e he] at decoded
    obtain ⟨out,read,eq⟩ := Option.map_eq_some_iff.mp decoded
    have missed : ¬ ∃ l w, Y l = some w ∧ w (⟨e,he⟩,i) = out := by
      rintro ⟨l,w,hw,y⟩
      obtain ⟨ok,agree⟩ := P.decode x (valid l w hw)
      apply notListed
      refine ⟨l,?_⟩
      simp only [list,hw]
      exact ⟨ok,(agree (⟨e,he⟩,i)).trans ((congrArg Prod.fst y).trans eq)⟩
    have h := bad ρ (⟨e,he⟩,i) row out read missed
    simp only [L.filled f e he i ρ] at h
    unfold cap
    rw [dif_pos he]
    exact h

#print axioms sound
end Checks
end
end FlowShop.Game.Projection.Bundle.Apply
