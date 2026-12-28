import SearchWorkRun
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def maxQuery (B : ℕ) := (B+1)*(3*(2*B+3)+1)+2*B+2*(B+B)+3
def radius (c B : ℕ) := B + maxQuery B + (maxQuery B+2)^c

theorem slot_limit {A : Runner} {c : ℕ} (H : SourceBounds A c) (q : ℕ) :
    A.slots q ≤ (q+2)^c := H.slots q q (Nat.lt_two_pow_self (n:=q)).le

theorem code_limit (v : Net Port) (a b B : ℕ)
    (hv : v.size ≤ B) (ha : a ≤ B) (hb : b ≤ B)
    (code : (encode v b).code.length ≤ (v.size+1)*(3*(2*B+3)+1)) :
    (encode v b).q a (b+v.size) 0 ≤ maxQuery B := by
  have y := code.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hv 1))
  unfold Formula.q maxQuery
  omega

def roundLimit (N : ℕ) := phaseLimit N + N + (N+1) + 1

theorem round_limit {A : Runner} {c B : ℕ} (H : SourceBounds A c) (s : A.Spec)
    (v : Net Port) (a b : ℕ) (t : Bool)
    (q : (encode v b).q a (b+v.size) 0 ≤ maxQuery B)
    (g : (runPhase A v a b t).circuit.size ≤ B) :
    (runPhase A v a b t).visits ≤ roundLimit (radius c B) := by
  let N := radius c B
  have sm : A.slots ((encode v b).q a (b+v.size) 0) ≤ N := by
    apply (slot_limit H _).trans
    apply (Nat.pow_le_pow_left (Nat.add_le_add_right q 2) c).trans
    unfold N radius
    omega
  have q' : (encode v b).q a (b+v.size) 0 ≤ N := by unfold N radius; omega
  have g' : (phase A v a b t).circuit.size ≤ N := g.trans (by unfold N radius; omega)
  have ph := phase_bound A s v a b N t q' sm g'
  simp only [runPhase,walk_eq,roundLimit]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add ph q') (Nat.add_le_add_right g' 1)) 1

/-- The total gate count simultaneously dominates both circuits, both
    witness lengths, the table length and the original verifier size. -/
theorem dimensions (A : Runner) (s : A.Spec) (i : ℕ) :
    let T := A.table i
    let D := A.firstFamily s i
    let E := A.secondFamily s i
    let g := A.totalCharge s i
    T.a ≤ g ∧ T.b ≤ g ∧ T.V.size ≤ g ∧ (T.inside D).size ≤ g ∧
    (T.accept D).size ≤ g ∧ (combined (T.target D) (T.width D) E.plans).size ≤ g := by
  intro T D E g
  have h₁ : T.b + T.V.size ≤ (T.inside D).size := (consumes D).2.2.1
  have h₂ : T.a + (T.accept D).size ≤
      (combined (T.target D) (T.width D) E.plans).size := (consumes E).2.2.1
  have h₃ : (T.accept D).size = (T.inside D).size + 1 := by simp only [Test.accept,Net.size_rename,Net.size_neg]
  have h₄ : g = (T.accept D).size + (combined (T.target D) (T.width D) E.plans).size := by
    rw [← extraction_gates]; rfl
  omega

def acceptLimit (B N : ℕ) :=
  3 + B + B + B + (B+1) + roundLimit N + negVisits B + (B+1)
def sampleLimit (c B : ℕ) :=
  acceptLimit B (radius c B) + roundLimit (radius c B) + B + 2

theorem sample_limit {A : Runner} {c B : ℕ} (H : SourceBounds A c)
    (s : A.Spec) (i : ℕ) (hi : i ≤ B) (hg : A.totalCharge s i ≤ B) :
    (sample A i).visits ≤ sampleLimit c B := by
  let T := A.table i
  let D := A.firstFamily s i
  let E := A.secondFamily s i
  let N := radius c B
  obtain ⟨ha,hb,hv,hx,hy,hz⟩ := dimensions A s i
  have a : T.a ≤ B := ha.trans hg
  have b : T.b ≤ B := hb.trans hg
  have v : T.V.size ≤ B := hv.trans hg
  have x : (T.inside D).size ≤ B := hx.trans hg
  have y : (T.accept D).size ≤ B := hy.trans hg
  have z : (combined (T.target D) (T.width D) E.plans).size ≤ B := hz.trans hg
  have q₁ := code_limit T.V T.a T.b B v a b (by
    simp only [encode,T,Runner.table,lower_rename,Net.size_rename]
    apply lower_size _ _ _ _ _ (limit_bound a b)
    change A.cert i + _ ≤ _
    change A.cert i ≤ B at b
    change ((A.verifier i).rename (Advised.limit (A.width i))).size ≤ B at v
    rw [Net.size_rename] at v
    omega)
  have q₂ := code_limit (T.accept D) 0 T.a B y (Nat.zero_le _) a (by
    simp only [encode,Test.accept,lower_rename,Net.size_rename]
    apply lower_size _ _ _ _ _ (switch_bound a)
    rw [Test.accept,Net.size_rename] at y
    omega)
  have left : (runPhase A T.V T.a T.b false).circuit = T.inside D := inner_eq A s i
  have first := round_limit H s _ _ _ false q₁ (by rw [left]; exact x)
  have second := round_limit H s _ _ _ true q₂ (by
    change (phase A (T.accept D) 0 T.a true).circuit.size ≤ B
    rw [phase_circuit A s]
    exact z)
  have raw : (A.verifier i).size ≤ B := by
    simpa only [T,Runner.table,Net.size_rename] using v
  have acc : (accept A i).visits ≤ acceptLimit B N := by
    change 3 + i + T.a + T.b + walk (A.verifier i) + (runPhase A T.V T.a T.b false).visits +
      negVisits (runPhase A T.V T.a T.b false).circuit.size +
      walk (runPhase A T.V T.a T.b false).circuit.neg ≤ _
    rw [left,walk_eq,walk_eq,Net.size_neg]
    have plus : (T.inside D).size+1 ≤ B := by
      simpa only [Test.accept,Net.size_rename,Net.size_neg] using y
    unfold acceptLimit negVisits N
    omega
  change (accept A i).visits + (runPhase A (accept A i).out 0 T.a true).visits + T.a + 2 ≤ _
  rw [accept_eq A s]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add acc second) a) 2

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

