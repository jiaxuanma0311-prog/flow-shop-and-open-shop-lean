import EliminateScale

namespace SharpFlow.Advice
namespace Eliminate

/-- Polynomial majorants in the dyadic index j. -/
def Moderate (f : Nat → Nat) : Prop := ∃ d : Nat, ∀ j : Nat, f j ≤ (j+2)^d

namespace Moderate
variable {f g : Nat → Nat}

theorem var : Moderate (fun j => j) := ⟨1,by intro j; simp⟩

theorem const (a : Nat) : Moderate (fun _ => a) := by
  refine ⟨a, fun j => Nat.le_trans ?_ (Nat.pow_le_pow_left (show 2 ≤ j+2 by omega) a)⟩
  change a ≤ 2^a
  induction a with
  | zero => decide
  | succ a ih =>
    have : 1 ≤ 2^a := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

theorem add (u : Moderate f) (v : Moderate g) : Moderate (fun j => f j + g j) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  refine ⟨a+b+1, fun j => ?_⟩
  have h : 0 < j+2 := by omega
  have u' := Nat.le_trans (ha j) (Nat.pow_le_pow_right h (show a ≤ a+b by omega))
  have v' := Nat.le_trans (hb j) (Nat.pow_le_pow_right h (show b ≤ a+b by omega))
  rw [Nat.pow_succ]
  change f j + g j ≤ _
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ j+2 by omega))
  omega

theorem mul (u : Moderate f) (v : Moderate g) : Moderate (fun j => f j * g j) := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  exact ⟨a+b, fun j => by rw [Nat.pow_add]; exact Nat.mul_le_mul (ha j) (hb j)⟩

theorem pow (u : Moderate f) (d : Nat) : Moderate (fun j => f j ^ d) := by
  obtain ⟨a,ha⟩ := u
  exact ⟨a*d, fun j => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (ha j) d⟩

theorem next (u : Moderate f) (d : Nat) : Moderate (fun j => nextLog d (f j)) := by
  have k := (((const 2).mul u).add (const 6)).add (const 2)
  exact ((k.pow d).add ((u.add (k.mul (const d))).add (const 5))).add (const 1)

theorem square (j : Nat) (h : 4 ≤ j) : j*j ≤ 2^j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  induction a with
  | zero => decide
  | succ a ih =>
    have hi := Nat.mul_le_mul_right (4+a) (show 4 ≤ 4+a by omega)
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

theorem dominate (d : Nat) : ∃ m, ∀ j : Nat, m ≤ j → (j+2)^d ≤ 2^j := by
  induction d with
  | zero => exact ⟨0, fun j _ => by rw [Nat.pow_zero]; exact Nat.one_le_two_pow⟩
  | succ d ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨2*(m+4+2^(d+2)), fun j hj => ?_⟩
    have nz : 0 ≤ (2:Nat)^(d+2) := Nat.zero_le _
    let t := j / 2
    have a : j+2 ≤ 2*(t+2) := by dsimp [t]; omega
    have b : 2^(d+2) ≤ t := by dsimp [t]; omega
    have c : 4 ≤ t := by dsimp [t]; omega
    have u : (t+2)^d ≤ 2^t := hm _ (by dsimp [t]; omega)
    have v : 2^(d+1) * (t+2) ≤ 2^t := by
      apply Nat.le_trans _ (square t c)
      have l := Nat.mul_le_mul_left (2^(d+1)) (show t+2 ≤ 2*t by omega)
      rw [← Nat.mul_assoc,← Nat.pow_succ] at l
      exact Nat.le_trans l (Nat.mul_le_mul_right _ b)
    apply Nat.le_trans (Nat.pow_le_pow_left a _)
    rw [Nat.mul_pow,Nat.pow_succ (t+2), Nat.mul_comm ((t+2)^d),
      ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul v u)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)

theorem negligible (u : Moderate f) : ∃ m, ∀ j, m ≤ j → f j ≤ 2^j := by
  obtain ⟨d,h⟩ := u
  obtain ⟨m,hm⟩ := dominate d
  exact ⟨m, fun j hj => Nat.le_trans (h j) (hm j hj)⟩

end Moderate

/-- If q has at least 2^j bits, an input-table verifier of size
2^poly(j) gives two searches requiring q^o(1) Boolean gates.
The exponent k is arbitrary, and the cutoff is independent of the row. -/
theorem subpower {A : Advised} {d : Nat} (s : A.Spec) (B : Budget A d)
    (c k : Nat) :
    ∃ j₀, ∀ j : Nat, j₀ ≤ j → ∀ i q : Nat, 2^(2^j) ≤ q →
    A.Small i ((j+2)^c) → (A.totalCharge s i)^k ≤ q := by
  have h : Moderate (fun j => (j+2)^c) := ⟨c,fun _ => Nat.le_refl _⟩
  obtain ⟨j₀,hj⟩ := ((((h.next d).next d).add (Moderate.const 1)).mul
    (Moderate.const k)).negligible
  refine ⟨j₀, fun j l i q hq H => ?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (Advised.total_bound s B H) k)
  rw [← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (hj j l)) hq

/-- Include the final advised computation on the original instance. -/
def Advised.charge (A : Advised) (s : A.Spec) (q : Nat) :=
  A.totalCharge s (A.row q) + Program.cost (A.decision q)

/-- When q has at most 2^(j+1) bits, a polynomial-size verifier in log q
satisfies this hypothesis for some c. -/
def RowBound (A : Advised) (c : Nat) : Prop :=
  ∀ q j : Nat, q < 2^(2^(j+1)) → A.Small (A.row q) ((j+2)^c)

theorem dyadic_max (q a : Nat) (h : 2^(2^a) ≤ q) :
    ∃ j : Nat, a ≤ j ∧ 2^(2^j) ≤ q ∧ q < 2^(2^(j+1)) := by
  suffices h' : ∀ b a : Nat, q < 2^(2^(a+b)) → 2^(2^a) ≤ q →
      ∃ j : Nat, a ≤ j ∧ 2^(2^j) ≤ q ∧ q < 2^(2^(j+1)) by
    apply h' (q+1) a _ h
    have inc (u : Nat) : u < 2^u := by
      induction u with
      | zero => decide
      | succ u ih => rw [Nat.pow_succ]; omega
    have := inc (a+(q+1))
    have := inc (2^(a+(q+1)))
    omega
  intro b
  induction b with
  | zero => intros a h k; exact False.elim ((Nat.not_lt_of_ge k) h)
  | succ b ih =>
    intro a m n
    by_cases l : q < 2^(2^(a+1))
    · exact ⟨a,Nat.le_refl _,n,l⟩
    · obtain ⟨j,hj,h1,h2⟩ := ih (a+1)
        (by rw [show a+1+b=a+(b+1) by omega]; exact m) (by omega)
      exact ⟨j,by omega,h1,h2⟩

theorem dyadic_cover (q : Nat) : ∃ r : Nat, q ≤ 2^r ∧ 2^r ≤ 2*(q+1) := by
  induction q with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ q ih =>
    obtain ⟨r,l,h⟩ := ih
    by_cases t : q < 2^r
    · exact ⟨r,t,by omega⟩
    · exact ⟨r+1,by rw [Nat.pow_succ];have := Nat.one_le_two_pow (n:=r); omega,
        by rw [Nat.pow_succ];omega⟩

theorem Advised.decision_bound {A : Advised} {d : Nat} (B : Budget A d) (q : Nat) :
    Program.cost (A.decision q) ≤ (8*(q+1))^d := by
  obtain ⟨r,l,h⟩ := dyadic_cover q
  have u := B.gates r q l
  rw [Nat.pow_mul,Nat.pow_add] at u
  apply Nat.le_trans u
  apply Nat.pow_le_pow_left
  omega

theorem row_subpower {A : Advised} {c d : Nat} (s : A.Spec)
    (B : Budget A d) (H : RowBound A c) (k : Nat) :
    ∃ cutoff, ∀ q, cutoff ≤ q → (A.totalCharge s (A.row q))^k ≤ q := by
  obtain ⟨j₀,h⟩ := subpower s B c k
  refine ⟨2^(2^j₀),fun q hq => ?_⟩
  obtain ⟨j,hj,h1,h2⟩ := dyadic_max q j₀ hq
  exact h j hj _ q h1 (H q j h2)

theorem Advised.charge_bound {A : Advised} {c d : Nat} (s : A.Spec)
    (B : Budget A d) (H : RowBound A c) :
    ∃ C, ∀ q, A.charge s q ≤ C + q + (8*(q+1))^d := by
  obtain ⟨j₀,h⟩ := subpower s B c 1
  refine ⟨2^(nextLog d (nextLog d ((j₀+2)^c))+1),fun q => ?_⟩
  apply Nat.add_le_add _ (Advised.decision_bound B q)
  by_cases hq : 2^(2^j₀) ≤ q
  · obtain ⟨j,hj,h1,h2⟩ := dyadic_max q j₀ hq
    have := h j hj _ q h1 (H q j h2)
    rw [Nat.pow_one] at this
    exact Nat.le_trans this (Nat.le_add_left _ _)
  · have lt : q < 2^(2^(j₀+1)) := Nat.lt_of_lt_of_le (by exact Nat.lt_of_not_le hq)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    exact Nat.le_trans (Advised.total_bound s B (H q j₀ lt)) (Nat.le_add_right _ _)

end Eliminate
end SharpFlow.Advice

