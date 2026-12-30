import JointTag
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
noncomputable section
set_option maxHeartbeats 900000
variable {S : Format} {C : ℕ → Net Port} {k r q m : ℕ}

def exponent (k r : ℕ) := k+2+((2*k+1)+3)*(r+1)

theorem specialise (len : m ≤ (q+2)^((2*k+1)+2)) :
    (m+2)^r ≤ (q+2)^(exponent k r) := by
  let a := (2*k+1)+2
  have v : q+2 ≤ (q+2)^a := Nat.le_self_pow (by unfold a;omega) _
  have b : m+2 ≤ (q+2)^(a+1) := by
    rw [pow_succ]
    change m ≤ (q+2)^a at len
    nlinarith [Nat.zero_le ((q+2)^a * q)]
  apply (Nat.pow_le_pow_left b r).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by unfold exponent a; nlinarith)

theorem specialised_bounds (hs : S.bounds k)
    (hc : ∀ n, (C n).size ≤ (n+2)^r) :
    SourceBounds (S.runner C) (exponent k r) := by
  have right {q : ℕ} : (q+2)^k ≤ (q+2)^(exponent k r) :=
    Nat.pow_le_pow_right (by omega) (by unfold exponent; omega)
  refine ⟨?_,fun i => (hs i).1.trans right,fun i => (hs i).2.trans right,?_,?_⟩
  · intro j q le
    exact (Prime.slot_budget j q le).trans (Nat.pow_le_pow_right (by omega)
      (by unfold exponent; omega))
  · intro i
    simp only [Format.runner,size]
    exact (hc _).trans (specialise (Format.spans hs i).1)
  · intro q
    simp only [Format.runner,size]
    exact (hc _).trans (specialise (Format.spans hs q).2)

/-- Polling every adjacency bit and the type fields of a circuit
needs only polynomial work if the size and per-probe work are polynomial. -/
def probes (n : ℕ) := 1 + n + n*n
theorem polling {n work : ℕ} (sz : n ≤ (m+2)^r) (cost : work ≤ (m+2)^r)
    (len : m ≤ (q+2)^((2*k+1)+2)) :
    probes n * work ≤ 3*((q+2)^(exponent k r))^3 := by
  let b := (q+2)^(exponent k r)
  have n' : n ≤ b := sz.trans (specialise len)
  have w' : work ≤ b := cost.trans (specialise len)
  have pos : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
  have ab : probes n ≤ 3*b^2 := by
    unfold probes
    nlinarith [Nat.mul_le_mul n' n']
  exact (Nat.mul_le_mul ab w').trans (by unfold b; exact le_of_eq (by ring))

end
end SharpFlow.Advice.Eliminate.Sampling.Flexible.Tagged
