import RouteMatchingTransport
import RouteCharge
namespace SharpFlow.Tests.Ports.Numbered
open Finset FlowShop.Walk Search
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000

open SharpFlow.Advice.Eliminate

abbrev Rank (X : Type) [Fintype X] := X ≃ Fin (Fintype.card X)

variable (H : Provider) {d n q e : ℕ}
def price (d n : ℕ) := (compile H n d).2
def scale (d n : ℕ) := (H.constant+136)*(n+d+1)^(H.exponent+8)
def budget (d N : ℕ) := N * scale H d N
def power (e : ℕ) := e+(H.constant+136)+(e+2)*(H.exponent+8)

theorem price_zero (d : ℕ) : price H d 0 = 0 := by simp [price,compile]

theorem scaled (even : Even d) (big : 6 ≤ d) {N : ℕ} (small : n ≤ N) :
    price H d n ≤ n * scale H d N := by
  rcases Nat.eq_zero_or_pos n with z|p
  · rw [z,price_zero]; exact Nat.zero_le _
  apply le_trans _ (Nat.le_mul_of_pos_left _ p)
  exact (fee H even big n).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_right small d)) _))

theorem family {I : Type} (s : Finset I) (size : I → ℕ)
    (even : Even d) (big : 6 ≤ d) {N : ℕ} (total : ∑ i ∈ s, size i ≤ N) :
    ∑ i ∈ s, price H d (size i) ≤ budget H d N := by
  apply le_trans (b:= ∑ i ∈ s, size i * scale H d N)
  · apply sum_le_sum
    intro i hi
    exact scaled H even big ((single_le_sum (f:=size) (fun _ _ => Nat.zero_le _) hi).trans total)
  rw [←sum_mul]
  exact Nat.mul_le_mul_right _ total

theorem triple {N : ℕ} (volume : N ≤ (q+2)^e) (deg : d ≤ (q+2)^e) :
    N+d+1 ≤ (q+2)^(e+2) := by
  rw [pow_add]
  have t : 0 < (q+2)^e := Nat.pow_pos (by omega)
  have z := Nat.mul_le_mul_left ((q+2)^e)
    (show 4 ≤ (q+2)^2 from Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 2)
  omega

theorem absorb (q N c t d e : ℕ) (volume : N ≤ (q+2)^e) (deg : d ≤ (q+2)^e) :
    N*(c*(N+d+1)^t) ≤ (q+2)^(e+c+(e+2)*t) := by
  have cp : c ≤ (q+2)^c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_add,pow_add,pow_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul volume (Nat.mul_le_mul cp (Nat.pow_le_pow_left (triple volume deg) _))

theorem polynomial {N : ℕ} (volume : N ≤ (q+2)^e) (deg : d ≤ (q+2)^e) :
    budget H d N ≤ (q+2)^power H e :=
  absorb q N (H.constant+136) (H.exponent+8) d e volume deg

theorem from_prime {N P r : ℕ} (prime : P = Prime.row q+2) (bound : N ≤ 2^(r*P)) :
    N ≤ (q+2)^(4*r) := by
  rw [prime,Nat.mul_comm r,pow_mul] at bound
  rw [pow_mul]
  exact bound.trans (Nat.pow_le_pow_left (Prime.radix_bound q) r)

theorem fixed_price {N r P : ℕ} (prime : P = Prime.row q+2)
    (bound : N ≤ 2^(r*P)) :
    budget H (2^13) N ≤ (q+2)^power H (4*r+13) :=
  polynomial H ((from_prime prime bound).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    ((Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 13).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- One pass through a port string, with no intermediate decoding. -/
def run {n d : ℕ} (T : Cache n) : (t : ℕ) → Fin n → (Fin t → Fin d) → Fin n × ℕ
  | 0,i,_ => (i,0)
  | t+1,i,z =>
    let next := read T i (z 0)
    let tail := run T t next (fun k => z k.succ)
    (tail.1,tail.2+8)

theorem run_ok {X : Type} (e : X ≃ Fin n) (t : ℕ)
    (x : X) (z : Fin t → Fin d) :
    let T := (compile H n d).1
    let a := run T t (e x) z
    e.symm a.1 = FlowShop.CurrentPaths.Seed.follow (walk H e d) t x z ∧ a.2 = 8*t := by
  induction t generalizing x with
  | zero => exact ⟨e.symm_apply_apply x,rfl⟩
  | succ t ih =>
    have h := ih (walk H e d x (z 0)) (fun k => z k.succ)
    simp only [walk,move,e.apply_symm_apply] at h
    simp only [run,FlowShop.CurrentPaths.Seed.follow,walk,move,h.1,h.2,Nat.mul_add,Nat.mul_one,and_self]

end SharpFlow.Tests.Ports.Numbered

