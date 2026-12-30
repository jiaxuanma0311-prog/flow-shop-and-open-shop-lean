import GapGameTrackBounds

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader

/-- Share the recursion for the two prefix maps. Each old word is
visited by both maps and the first output list is copied on append. -/
def words : ℕ → List Bits × ℕ
  | 0 => ([[]],1)
  | j+1 =>
    let v := words j
    ((v.1.map (false :: ·)) ++ (v.1.map (true :: ·)),v.2 + 3*v.1.length)

theorem words_ok (k : ℕ) : (words k).1 = allBits k ∧ (words k).2 + 2 = 3 * 2^k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [words,ih.1,allBits_length,pow_succ]
    exact ⟨rfl,by omega⟩

namespace Parsed

variable (p : Parsed)
def trial (w : Bits) : Bool × ℕ :=
  let z := w.toArray
  let result := p.check (fun i => z[i.val]?.getD false) p.form.1.size
  (result.1,z.size+result.2)

theorem trial_ok (w : Bits) (h : w.length = p.k) :
    p.trial w = (p.view.F.sat p.view.x (p.view.v++w),p.k+1+3*p.form.1.size) := by
  let z := fun i : Fin (p.k+1) => w.toArray[i.val]?.getD false
  have out : List.ofFn (fun i : Fin p.k => z i.castSucc) = w := by
    apply List.ext_getElem
    · rw [List.length_ofFn,h]
    · intro i hi hj
      simp [z,hj]
  apply Prod.ext
  · change p.test z = _
    rw [p.test_eq,predicate]
    exact congrArg (fun u => p.view.F.sat p.view.x (p.view.v++u)) out
  · simp only [trial,p.check_eq _ _ le_rfl,List.size_toArray,h,Nat.add_assoc]

/-- Eager evaluation is an upper bound on the cost of short-circuit
evaluation. One extra visit per assignment combines the answer bits. -/
def tryRows : List Bits → Bool × ℕ
  | [] => (false,0)
  | w::ws =>
    let u := p.trial w
    let rest := tryRows ws
    (u.1 || rest.1, u.2+1 + rest.2)

theorem tryRows_ok (ws : List Bits) (h : ∀ w ∈ ws, w.length = p.k) :
    p.tryRows ws = (ws.any (fun w => p.view.F.sat p.view.x (p.view.v++w)),
      ws.length*(p.k+1+3*p.form.1.size+1)) := by
  induction ws with
  | nil => simp [tryRows]
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [tryRows,ht,p.trial_ok _ hw,List.any_cons,List.length_cons,Nat.succ_mul]
    exact Prod.ext rfl (Nat.add_comm _ _)

def exhaustive (p : Parsed) : Bool × ℕ :=
  let table := words p.k
  let z := p.tryRows table.1
  (z.1,z.2+table.2)

theorem exhaustive_ok :
    p.exhaustive.1 = (allBits p.view.k).any
      (fun w => p.view.F.sat p.view.x (p.view.v++w)) ∧
    p.exhaustive.2 + 2 = 2^p.k * (p.k+3*p.form.1.size+5) := by
  obtain ⟨a,b⟩ := words_ok p.k
  have h : ∀ w ∈ allBits p.k, w.length = p.k := fun w hw => (allBits_mem w).mp hw
  simp only [exhaustive,a,p.tryRows_ok _ h,allBits_length]
  refine ⟨rfl,?_⟩
  rw [Nat.add_assoc,b]
  ring

theorem exhaustive_bound {B : ℕ} (small : p.requestBits.length ≤ B) :
    p.exhaustive.2 ≤ 2^B * (4*B+5) := by
  simp only [requestBits,view,Frame.view,Formula.input,Formula.code,
    List.length_append,Array.length_toList,unary_length] at small
  have k : p.k ≤ B := by omega
  have size : p.form.1.size ≤ B := by omega
  refine (Nat.le_add_right _ 2).trans ?_
  rw [p.exhaustive_ok.2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) k) (by omega)
end Parsed

#print axioms Parsed.exhaustive_bound
end SharpFlow.Advice.Eliminate.Closing.Codec.Reader
