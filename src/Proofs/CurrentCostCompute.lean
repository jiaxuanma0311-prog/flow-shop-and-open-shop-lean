import CurrentCostLedger
namespace CurrentUpper.Charged
open Finset FlowShop FlowShop.Compression FlowShop.Multiscale FlowShop.Whole
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {s : Shop} {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {ω M : ℝ} (o : Solver ω M) (d : Cuts s k I) (hk : 0 < k)
  (area : ∀ i, (∑ t ∈ sameJob d i, (2:ℝ)^itemExponent d t) ≤ 6*k)

def advance (j : ℕ) (v : I → ℤ) :=
  let a := actual (data d hk area) j v
  shift v (fun i => sign o a (a.col i)) (2^j)

/-- Sequential recurrence in descending round order. The state for
    stage t+1 reads the saved state of stage t and makes one signing call. -/
def stage : ℕ → I → ℤ
  | 0 => (Greedy.plan d hk area).initial
  | t+1 => advance o d hk area (roundsFor k - (t+1)) (stage t)

def history (j : ℕ) := stage o d hk area (roundsFor k - j)

theorem history_ok (km : k ≤ s.m) :
    follows o d hk area (history o d hk area) := by
  refine ⟨by simp only [history,Nat.sub_self,stage],?_⟩
  intro j hj
  have g := (asPrepared d hk km (Greedy.plan d hk area)).partition
  refine ⟨(certified o (actual_legal g hj _)).1,?_⟩
  have e := congrArg (fun t => stage o d hk area t)
    (show roundsFor k-j = roundsFor k-(j+1)+1 by omega)
  dsimp only at e
  rw [history,e,stage,show roundsFor k - (roundsFor k - (j+1)+1) = j by omega]
  rfl

/-- Each depth is stored before supports are built. Reuse the depth
    table across all sources. -/
def bucket (x : ℕ → I → ℤ) (j a : ℕ) (i : I) :=
  (quotient (x (j+1) i).toNat (2^a * 2^itemExponent d i) (172*k)).1
def hitTest (x : ℕ → I → ℤ) (j : ℕ) (r : Source I) (i : I) :=
  decide (hits (d.item i) r.2.1 ∧ itemExponent d i = itemExponent d r.1 ∧
    bucket d x j r.2.2 i = bucket d x j r.2.2 r.1)

theorem tests {x : ℕ → I → ℤ} (run : follows o d hk area x)
    (j : Fin (roundsFor k)) (t : Source I) (i : I) :
    hitTest d x j.val t i = true ↔
    i ∈ support (data d hk area) (x (j.val+1)) t := by
  have h (l : I) : (bucket d x j.val t.2.2 l:ℤ) =
      x (j.val+1) l / (2^t.2.2 * 2^itemExponent d l) := by
    have w := (bucket_checked d hk area o run l j.isLt
      (2^t.2.2 * 2^itemExponent d l) (by positivity)).1
    push_cast at w
    exact w
  simp only [hitTest,decide_eq_true_eq,d.cover,support,hitRow,supportAt,
    mem_filter,mem_univ,true_and]
  change (_ ∧ itemExponent d i = itemExponent d t.1 ∧ _) ↔
    (_ ∧ itemExponent d i = itemExponent d t.1 ∧ _)
  refine and_congr_right fun _ => and_congr_right fun he => ?_
  rw [← Int.natCast_inj,h i,h t.1,he]
  rfl

theorem packed_support {x : ℕ → I → ℤ} (run : follows o d hk area x)
    (j : Fin (roundsFor k)) (t : Source I) :
    pack (hitTest d x j.val t) univ.toList =
      (key (support (data d hk area) (x (j.val+1)) t),2*Fintype.card I) := by
  have eq : hitTest d x j.val t =
      fun i => decide (i ∈ support (data d hk area) (x (j.val+1)) t) := by
    funext i
    exact Bool.eq_iff_iff.mpr (by rw [tests o d hk area run j t i,decide_eq_true_eq])
  rw [eq]
  exact Prod.ext rfl (by rw [pack_work,length_toList,card_univ])

def fee (x : ℕ → I → ℤ) := Events.extra d x hk area +
  scanCharge d + ∑ j, calls o d hk area x j

theorem fee_le (km : k ≤ s.m) (hn : 0 < s.n)
    (lo : 2 < ω) (hi : ω < 593/250) (hM : 0 ≤ M) (x : ℕ → I → ℤ) :
    (fee o d hk area x:ℝ) ≤ factor ω M 322600 * ((s.n*s.m:ℕ):ℝ)^(1093/250:ℝ) := by
  apply bill o d hk area km hn lo hi hM (by norm_num : (0:ℝ) ≤ 322600)
  exact_mod_cast Events.extra_le d x hk area km hn

end
end CurrentUpper.Charged

