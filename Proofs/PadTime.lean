import PadTuples

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

/-- An integer envelope for quasipolynomial time, including short inputs. -/
def QBound (f : ℕ → ℕ) : Prop :=
  ∃ a, ∀ j n : ℕ, n ≤ 2^j → f n ≤ 2^((j+2)^a)

def clock (a n : ℕ) := 2^(((n+2).log2+1)^a)

namespace QBound
variable {f g : ℕ → ℕ}

theorem of_exp {b : ℕ → ℕ} (hb : Moderate b)
    (bound : ∀ j n : ℕ, n ≤ 2^j → f n ≤ 2^(b j)) : QBound f := by
  obtain ⟨a,h⟩ := hb
  exact ⟨a,fun j n le => (bound j n le).trans (Nat.pow_le_pow_right (by decide) (h j))⟩

theorem id : QBound (fun n => n) := of_exp Moderate.var (fun _ _ h => h)
theorem const (d : ℕ) : QBound (fun _ => d) :=
  of_exp (Moderate.const d) (fun _ _ _ => Nat.lt_two_pow_self.le)

theorem mono (hg : QBound g) (h : ∀ n, f n ≤ g n) : QBound f := by
  obtain ⟨a,ha⟩ := hg
  exact ⟨a,fun j n l => (h n).trans (ha j n l)⟩

theorem comp (hg : QBound g) (hf : QBound f) : QBound (fun n => g (f n)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have e : Moderate (fun j => (j+2)^a) := ⟨a,fun _ => le_rfl⟩
  exact of_exp ((e.add (Moderate.const 2)).pow b)
    (fun j n h => hb _ _ (ha j n h))

theorem mul (hf : QBound f) (hg : QBound g) : QBound (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have e (c : ℕ) : Moderate (fun j => (j+2)^c) := ⟨c, fun _ => le_rfl⟩
  exact of_exp ((e a).add (e b)) (fun j n h =>
    (Nat.mul_le_mul (ha j n h) (hb j n h)).trans (by rw [pow_add]))

theorem add (hf : QBound f) (hg : QBound g) : QBound (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have e (c : ℕ) : Moderate (fun j => (j+2)^c) := ⟨c, fun _ => le_rfl⟩
  refine of_exp (((e a).add (e b)).add (Moderate.const 1)) ?_
  intro j n h
  dsimp only
  have u := (ha j n h).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ ((j+2)^b)))
  have v := (hb j n h).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ ((j+2)^a)))
  rw [pow_succ]
  omega

theorem pow (hf : QBound f) (k : ℕ) : QBound (fun n => f n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem clock_bound (a : ℕ) : QBound (clock a) := by
  refine of_exp ((Moderate.var.add (Moderate.const 3)).pow a) ?_
  intro j n le
  have x : (n+2).log2 < j+2 := by
    apply (Nat.log2_lt (by omega : n+2 ≠ 0)).mpr
    rw [pow_add]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) a)

theorem envelope (hf : QBound f) : ∃ a, 1 ≤ a ∧ ∀ n, f n ≤ clock a n := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨2*k+1,by omega,fun n => ?_⟩
  let j := (n+2).log2+1
  have l : 2 ≤ j := by
    have l := Nat.lt_log2_self (n:=n+2)
    by_contra! low
    have ub := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 1 by omega)
    change n+2 < 2^j at l
    omega
  have le : n ≤ 2^j := (Nat.le_add_right n 2).trans (Nat.lt_log2_self (n:=n+2)).le
  apply (hk j n le).trans
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.pow_le_pow_left (show j+2 ≤ j^2 by nlinarith) k).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem subpower (hf : QBound f) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (f (Prime.row n))^k ≤ n := by
  obtain ⟨a,h⟩ := hf.pow k
  obtain ⟨j₀,w⟩ := (((Moderate.var.add (Moderate.const 5)).pow a)).negligible
  refine ⟨2^(2^j₀),fun n hn => ?_⟩
  obtain ⟨j,hj,lo,hi⟩ := dyadic_max n j₀ hn
  have hb := Prime.upper hi.le (Nat.two_pow_pos (j+1))
  have hr := Prime.fits n n le_rfl
  unfold Prime.slots at hr
  have row : Prime.row n ≤ 2^(j+3) := by
    rw [show j+3=j+1+2 by omega,pow_add]
    omega
  apply (h (j+3) _ row).trans
  exact (Nat.pow_le_pow_right (by decide) (w j hj)).trans lo

end QBound
end SharpFlow.Advice.Eliminate.Wiring.Padding
