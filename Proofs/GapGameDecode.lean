import GapGameRepeat

namespace FlowShop.Game.Projection
open scoped BigOperators
open Classical
noncomputable section

variable {E X Y L S K I J : Type}
variable (G : Projection E X Y L S)

variable {R J A Z : Type}

/-- Position identifiers include the old left vertex. Only queried positions
    are kept. Query occurrences themselves are never identified. -/
structure Decoder (G : Projection E X Y L S) (R J A Z : Type) where
  q : E → R → J → Z
  onto : ∀ z, ∃ e r j, q e r j = z
  sym : E → R → (J → A) → Option S

namespace Decoder
variable {G} (D : G.Decoder R J A Z)

def compose : Projection (J × E × R) (R × Y) Z ((E → J → A) × S) A where
  left u := (u.2.2, G.right u.2.1)
  right u := D.q u.2.1 u.2.2 u.1
  proj u a := a.1 u.2.1 u.1
  valid x a := ∀ e, G.right e = x.2 → D.sym e x.1 (a.1 e) = some a.2
  onto z := by
    obtain ⟨e,r,j,h⟩ := D.onto z
    exact ⟨(j,e,r),h⟩

def PerfectDecode := ∀ a : X → L, (∀ x, G.valid x (a x)) →
    ∃ f : Z → A, ∀ e r, D.sym e r (fun j => f (D.q e r j)) = some (G.proj e (a (G.left e)))

theorem complete (h : D.PerfectDecode) (good : G.Perfect) : D.compose.Perfect := by
  obtain ⟨a,b,ha,hb⟩ := good
  obtain ⟨f,hf⟩ := h a ha
  refine ⟨fun x => (fun e j => f (D.q e x.1 j),b x.2), f, ?_, fun _ => rfl⟩
  intro x e he
  rw [hf,hb,he]

variable [Fintype E] [Fintype J] [Fintype R]

/-- A local version of the robust list-decoding guarantee. The values of cap
    bound every bad response, averaged only over the coordinates of x. -/
def Robust (T : ℕ) := ∀ f : Z → A, ∀ x : X,
  ∃ (list : Fin (2*T) → L) (cap : R → E → ℝ),
    (∀ r e, 0 ≤ cap r e) ∧
    (∀ r e, G.left e = x → ∀ (row : J → A) s,
      D.sym e r row = some s → (¬ ∃ k, G.validHit e (list k) s) →
        avg (fun j => ind (row j = f (D.q e r j))) ≤ cap r e) ∧
    (avg (fun r => ∑ e, ind (G.left e = x) * cap r e) ≤
      (∑ e, ind (G.left e = x)) * (1/(T:ℝ)))

variable [Fintype X] [Nonempty E] [Nonempty R] [Nonempty J]

omit [Nonempty J] [Fintype J] [Nonempty R] in
theorem combine_caps (cap : X → R → E → ℝ) (eps : ℝ)
    (h : ∀ x, avg (fun r => ∑ e, ind (G.left e = x) * cap x r e) ≤
      (∑ e, ind (G.left e = x)) * eps) :
    avg (fun r => avg (fun e => cap (G.left e) r e)) ≤ eps := by
  have est := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  rw [←avg_sum,←Finset.sum_mul,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun x e => ind (G.left e = x))] at est
  have left (r : R) : (∑ x, ∑ e, ind (G.left e = x) * cap x r e) = ∑ e, cap (G.left e) r e := by
    rw [Finset.sum_comm]
    simp [ind]
  simp_rw [left] at est
  have est' : avg (fun r => ∑ e, cap (G.left e) r e) ≤ cardR E * eps := by
    simpa [ind,cardR] using est
  rw [avg_flip,avg,←avg_sum]
  exact (div_le_iff₀ (card_pos E)).mpr (by rw [mul_comm]; exact est')

theorem sound {T : ℕ} (t : 0 < T) (h : G.RobustSound (1/(T:ℝ)^2))
    (dec : D.Robust T) : D.compose.RobustSound (3/(T:ℝ)) := by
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
  have bad := (avg_mono fun r => avg_mono (rows r)).trans (combine_caps cap _ total)
  have out := G.recovery_step T t h list s accept ub bad
  change avg (fun u : J × E × R => v u.2.2 u.2.1 u.1) ≤ _
  rw [avg_prod, avg_prod]
  exact out

#print axioms sound
end Decoder

end
end FlowShop.Game.Projection
