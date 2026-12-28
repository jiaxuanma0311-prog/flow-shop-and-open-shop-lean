import GapGameTrackParseCost

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader
open FlowShop.Game.Projection (Bundle)

namespace Parsed
variable (p : Parsed) (z : Fin (p.k+1) → Bool)

/-- Direct indexed reads. The candidate extends the prefix without
materializing their concatenation. Out-of-range reads are false. -/
def fetch : Port → Bool
  | .lit b => b
  | .key i => p.x[i]?.getD false
  | .bit i =>
    if i < p.v.size then p.v[i]?.getD false
    else if h : i-p.v.size < p.k then z ⟨i-p.v.size,by omega⟩ else false

theorem fetch_eq :
    p.fetch z = read p.x.toList (p.v.toList ++ List.ofFn (fun i : Fin p.k => z i.castSucc)) := by
  funext a
  cases a with
  | lit => rfl
  | key i => simp [fetch,read,atBit]
  | bit i =>
    by_cases h : i < p.v.size
    · rw [fetch,if_pos h,read,atBit,List.getElem?_append_left (by simpa using h)]
      simp
    · rw [fetch,if_neg h,read,atBit,List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
      simp only [Array.length_toList,List.getElem?_ofFn]
      split <;> rfl

/-- One output-port probe and one three-port probe per equation,
independent of the values of earlier equations. -/
def check : ℕ → Bool × ℕ
  | 0 => (p.fetch z p.form.2,1)
  | n+1 =>
    let a := check n
    let g := p.form.1[n]?.getD ⟨.lit false,.lit false,.lit false⟩
    (g.holds (p.fetch z) && a.1, a.2+3)

theorem check_eq (n : ℕ) (h : n ≤ p.form.1.size) :
    p.check z n = (((p.form.1.toList.take n).all (fun g => g.holds (p.fetch z))) &&
      p.fetch z p.form.2, 1+3*n) := by
  induction n with
  | zero => simp [check]
  | succ n ih =>
    have lt : n < p.form.1.size := by omega
    rw [check,ih lt.le,List.take_succ_eq_append_getElem (by simpa using lt)]
    simp [lt,Nat.mul_succ,Nat.add_assoc,Bool.and_assoc,Bool.and_left_comm]

def test (p : Parsed) (z : Fin (p.k+1) → Bool) := (p.check z p.form.1.size).1

theorem test_eq : p.test = predicate p.view.F p.view.x p.view.v p.view.k := by
  funext v
  unfold test
  rw [check_eq _ _ _ le_rfl,fetch_eq]
  simp [predicate,view,Frame.view,Formula.sat]

noncomputable def game (p : Parsed) : Bundle := Bundle.base p.test

end Parsed

theorem result_size (s : State) (p : Parsed) (e : result s = some p) :
    p.form.1.size ≤ space s := by
  cases s <;> simp only [result,reduceCtorEq,Option.some.injEq] at e
  subst p
  rw [space]
  omega

/-- A successful scan feeds precisely the initial projection game used
by the reduction. The game here describes the instance; its predicate
can be evaluated without a truth table. -/
theorem entry (r : Request) :
    ∃ p : Parsed, result (scan r.bits).state = some p ∧
      p.game = Bundle.base (predicate r.F r.x r.v r.k) ∧ p.advice.toList = r.w ∧
      ∀ z, (scan r.bits).steps + (p.check z p.form.1.size).2 ≤ 4*r.bits.length+2 := by
  obtain ⟨p,hp,eq,_,_⟩ := request_array r
  refine ⟨p,hp,?_,congrArg Data.w eq,?_⟩
  · rw [Parsed.game,p.test_eq]
    exact congrArg (fun u : Data => Bundle.base (predicate u.F u.x u.v u.k)) eq
  · intro z
    have upper := peak r.bits
    rw [←(precise initial #[] r.bits).1] at upper
    change space (scan r.bits).state ≤ _ at upper
    have size := (result_size _ _ hp).trans upper
    clear * - size
    rw [(clock r.bits).1,p.check_eq _ _ le_rfl]
    dsimp only
    omega

#print axioms entry

end SharpFlow.Advice.Eliminate.Closing.Codec.Reader
