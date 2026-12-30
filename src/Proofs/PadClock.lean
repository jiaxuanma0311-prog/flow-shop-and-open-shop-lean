import PadSigma

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

/-- The two indices describe the output length and a running-time
    majorant. Each rule operates on ordinary unary tapes. -/
inductive Writer : (ℕ → ℕ) → (ℕ → ℕ) → Prop where
  | length : Writer (fun n => (n+2).log2+1) (fun n => (n+2)^2)
  | power {f t} (k : ℕ) : Writer f t →
      Writer (fun n => (f n)^k) (fun n => t n + ((f n)^k)^2)
  | double {f t} : Writer f t →
      Writer (fun n => 2^(f n)) (fun n => t n + (2^(f n))^2)
  | slow {f t u} : Writer f t → (∃ c, ∀ n, t n ≤ c * u n) → Writer f u

theorem clock_large {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : n+2 ≤ clock a n := by
  let j := (n+2).log2+1
  have hj : j ≤ j^a := by
    simpa using Nat.pow_le_pow_right (show 0 < j by dsimp [j]; omega) ha
  exact (Nat.lt_log2_self (n:=n+2)).le.trans (Nat.pow_le_pow_right (by decide) hj)

theorem clock_mono (a : ℕ) : Monotone (clock a) := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (log_up (Nat.add_le_add_right h 2)) 1) a)

theorem clock_write {a : ℕ} (ha : 1 ≤ a) :
    Writer (clock a) (fun n => (clock a n)^2) := by
  refine Writer.slow (Writer.double (Writer.power a Writer.length)) ⟨3,fun n => ?_⟩
  have h₁ := Nat.pow_le_pow_left (clock_large ha n) 2
  have h₂ := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=((n+2).log2+1)^a)).le 2
  unfold clock at *
  omega

def pad (f : ℕ → ℕ) (L : W → Prop) (w : W × ℕ) : Prop :=
  w.2 = f w.1.mass - w.1.mass ∧ L w.1

def guess (k : ℕ) (part : W → W) (L : W → Prop) (x : W) : Prop :=
  ∃ v : Bits, v.length ≤ ((part x).mass+2)^k ∧ L (.pair x (bits v))

def room (k n : ℕ) := n+2*(n+2)^k+2

theorem bits_size (s : Bits) : (bits s).mass = 2*s.length + 1 := by
  induction s with
  | nil => rfl
  | cons b l ih =>
    change 1 + (bits l).mass + 1 = 2*(l.length+1)+1
    omega

theorem room_ok {x : W} {u : Bits} {k : ℕ} (hu : u.length ≤ (x.mass+2)^k) :
    (W.pair x (bits u)).mass ≤ room k x.mass := by
  rw [W.mass,bits_size,room]
  omega

theorem room_poly (k : ℕ) : Moderate (room k) :=
  (Moderate.var.add ((Moderate.const 2).mul
    ((Moderate.var.add (Moderate.const 2)).pow k))).add (Moderate.const 2)

theorem poly_q {f : ℕ → ℕ} (hf : Moderate f) : QBound f := by
  obtain ⟨a,h⟩ := hf
  exact ((QBound.id.add (QBound.const 2)).pow a).mono h

end SharpFlow.Advice.Eliminate.Wiring.Padding
