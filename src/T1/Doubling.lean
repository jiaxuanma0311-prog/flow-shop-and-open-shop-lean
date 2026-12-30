import T1.CostInput
import T1.CostLedger

/-! The doubling loops from Steps 1 and 4.1. Fuel is only a termination
bound. The cost component counts the two tests in a successful last
iteration. Each unsuccessful iteration also decrements fuel, increments
the exponent and doubles the two registers for the power and product. -/
namespace FinalT1.Cost
open Finset

structure Hit where
  exponentFound : ℕ
  power : ℕ
  product : ℕ
  steps : ℕ

def doubles (x : ℕ) : ℕ → ℕ → ℕ → ℕ → Hit
  | 0, j, a, b => ⟨j,a,b,1⟩
  | f+1, j, a, b =>
    if x ≤ b then ⟨j,a,b,2⟩
    else
      let y := doubles x f (j+1) (a+a) (b+b)
      { y with steps := 6 + y.steps }

def seek (x y m : ℕ) := doubles x (m+1) 0 1 y

theorem doubles_spec {x y k : ℕ} (stop : x ≤ 2^k*y)
    (first : ∀ j < k, 2^j*y < x) (f j : ℕ) (hj : j ≤ k) (hf : k < j+f) :
    doubles x f j (2^j) (2^j*y) = ⟨k,2^k,2^k*y,6*(k-j)+2⟩ := by
  induction f generalizing j with
  | zero => omega
  | succ f ih =>
    rcases hj.eq_or_lt with rfl|lt
    · rw [doubles,if_pos stop]
      simp
    · rw [doubles,if_neg (not_le_of_gt (first j lt))]
      have rec := ih (j+1) lt (by omega)
      rw [pow_succ,Nat.mul_comm _ 2,two_mul,add_mul] at rec
      rw [rec]
      dsimp only
      congr 1
      omega

theorem seek_spec {x y m k : ℕ} (stop : x ≤ 2^k*y)
    (first : ∀ j < k, 2^j*y < x) (cap : k ≤ m) :
    seek x y m = ⟨k,2^k,2^k*y,6*k+2⟩ := by
  simpa [seek] using doubles_spec stop first (m+1) 0 (Nat.zero_le _) (by omega)

variable (s : Shop)

theorem fuel : Nat.clog 2 s.m ≤ s.m :=
  (Nat.le_pow_iff_clog_le (by decide)).1 Nat.lt_two_pow_self.le

def largest := seek s.m 1 s.m
def raised := seek (s.m+1) (2*(s.r+1)) s.m
def base (i : s.Op) := seek (s.p i.val*s.m) s.B s.m

theorem largest_spec : largest s =
    ⟨Nat.clog 2 s.m,2^(Nat.clog 2 s.m),2^(Nat.clog 2 s.m),6*Nat.clog 2 s.m+2⟩ := by
  have lo (j) (hj : j < Nat.clog 2 s.m) : 2^j*1 < s.m := by
    rw [mul_one,← not_le,Nat.le_pow_iff_clog_le (by decide),not_le]
    exact hj
  have hi := Nat.le_pow_clog (by decide : 1 < 2) s.m
  simpa [largest] using seek_spec (by rw [mul_one]; exact hi) lo (fuel s)

theorem raised_spec : raised s =
    ⟨s.ell,2^s.ell,2^s.ell*(2*(s.r+1)),6*s.ell+2⟩ := by
  apply seek_spec _ _ (s.ell_le.trans (fuel s))
  · rw [←mul_assoc,←pow_succ]
    exact s.ell_spec.2
  · intro j hj
    rw [←mul_assoc,←pow_succ]
    exact Nat.lt_succ_of_le ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)).trans
      s.ell_spec.1)

theorem base_spec (i : s.Op) :
    let d := s.ordinary (s.p i.val)
    base s i = ⟨d,2^d,2^d*s.B,6*d+2⟩ := by
  apply seek_spec ((s.ordinary_iff (s.B_pos i)).1 le_rfl) _ ((s.ordinary_le i).trans (fuel s))
  intro j hj
  exact lt_of_not_ge fun h => (not_le.mpr hj) ((s.ordinary_iff (s.B_pos i)).2 h)

/-- The modified algorithm stores the raised threshold once.
A nominal query only needs the stored exponent and power. -/
def choose (v : Bool) (threshold : ℕ × ℕ) (i : s.Op) : ℕ × ℕ × ℕ :=
  let t := base s i
  if v = true ∧ s.B < s.p i.val*s.m ∧ t.exponentFound < threshold.1 then
    (threshold.1,threshold.2,t.steps+14)
  else (t.exponentFound,t.power,t.steps+14)

def selectLengths (v : Bool) :=
  let t := raised s
  choose s v (t.exponentFound,t.power)

theorem selectLengths_spec (v : Bool) (i : s.Op) :
    selectLengths s v i =
      (s.e v i,2^s.e v i,6*s.ordinary (s.p i.val)+16) := by
  simp only [selectLengths,choose,raised_spec,base_spec,Shop.e,Shop.rounded]
  split
  next cond =>
    rw [if_pos ⟨cond.1,cond.2.1⟩,max_eq_right cond.2.2.le]

  next cond =>
    split
    next h =>
      rw [max_eq_left (le_of_not_gt fun lt => cond ⟨h.1,h.2,lt⟩)]

    next => rfl

def lengthCost (v : Bool) :=
  (largest s).steps + (raised s).steps + 16 +
    ∑ i : s.Op, (selectLengths s v i).2.2

theorem lengthCost_le (v : Bool) :
    lengthCost s v ≤ 12*s.q + 16 + s.N*(22*s.q) := by
  have q : s.q = 1 + Nat.clog 2 s.m := rfl
  have per (i : s.Op) : (selectLengths s v i).2.2 ≤ 22*s.q := by
    rw [selectLengths_spec]
    dsimp only
    have := s.ordinary_le i
    omega
  have sum := sum_le_sum (s:=univ) fun i _ => per i
  rw [sum_const,card_univ,smul_eq_mul] at sum
  have enough := sum.trans (Nat.mul_le_mul_right _ s.ops_le)
  unfold lengthCost
  rw [largest_spec,raised_spec]
  dsimp only
  have := s.ell_le
  omega

theorem lengthBudget (v : Bool) :
    lengthCost s v + 20*(s.q+8) ≤
      pass 10 12 6 8 (s.q+8) + pass 8 6 6 4 ((s.N+1)*s.q) := by
  have b := lengthCost_le s v
  rw [mul_left_comm s.N] at b
  unfold pass
  rw [Nat.add_mul s.N 1,one_mul]
  omega

theorem lengthExecution (v : Bool) :
    (largest s).exponentFound+1 = s.q ∧
    (largest s).power = 2^Nat.clog 2 s.m ∧
    (raised s).power = 2^s.ell ∧
    (∀ i : s.Op, (selectLengths s v i).1 = s.e v i ∧
      (selectLengths s v i).2.1 = 2^s.e v i) ∧
    lengthCost s v ≤ prepare (s.N+1) s.q := by
  refine ⟨by rw [largest_spec,Shop.q]; exact Nat.add_comm _ _,
    by rw [largest_spec],by rw [raised_spec],?_,?_⟩
  · intro i
    rw [selectLengths_spec]
    exact ⟨rfl,rfl⟩
  · have h := lengthBudget s v
    unfold prepare
    omega
end FinalT1.Cost

namespace FinalT1.Cost
/-- Reachable register states of seek. The two doubling registers have
initial values 1 and y. -/
inductive Seen (x y m : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
 | start : Seen x y m (m+1) 0 1 y
 | step {f j a b} : Seen x y m (f+1) j a b → b < x →
     Seen x y m f (j+1) (a+a) (b+b)

theorem seen_spec {x y m f j a b k : ℕ} (hx : x ≤ 2^k*y)
    (st : Seen x y m f j a b) : f+j = m+1 ∧ j ≤ k ∧ a = 2^j ∧ b = 2^j*y := by
  induction st with
  | start => simp
  | @step f j a b prev go ih =>
    obtain ⟨rem,hj,rfl,rfl⟩ := ih
    have lt : j < k := by
      rcases hj.eq_or_lt with h|h
      · subst j; omega
      · exact h
    rw [pow_succ, Nat.mul_comm _ 2,two_mul,add_mul]
    exact ⟨by omega,lt,rfl,rfl⟩

variable (s : Shop)

def request (x y : ℕ) : Prop :=
  (x = s.m ∧ y = 1) ∨
  (x = s.m+1 ∧ y = 2*(s.r+1)) ∨
  (∃ i : s.Op, x = s.p i.val * s.m ∧ y = s.B)

theorem request_size {x y : ℕ} (req : request s x y) :
    x ≤ 2^s.q*y ∧ y ≤ 2^(input s+1) := by
  have hm := Nat.le_pow_clog (by decide : 1 < 2) s.m
  have lb : 2^s.q ≤ 2^(input s) := Nat.pow_le_pow_right (by decide) (input_q s)
  have um : s.m ≤ 2^s.q := hm.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  rcases req with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact ⟨by simpa using um, Nat.one_le_pow _ _ (by decide)⟩
  · constructor
    · have h := Nat.mul_le_mul_right (2*(s.r+1)) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (s.ell_le.trans (Nat.le_add_left _ 1)))
      apply le_trans _ h
      rw [←mul_assoc,←pow_succ]
      exact s.ell_spec.2
    · rw [pow_succ]
      have := s.r_lt
      omega
  · rw [mul_comm (s.p i.val)]
    exact ⟨Nat.mul_le_mul um (s.p_le i),
      (input_B s).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩

theorem register_bits {x y f j a b : ℕ}
    (req : request s x y) (st : Seen x y s.m f j a b) :
    let top := 2^(2*input s+2)
    x < top ∧ y < top ∧ f < top ∧ j < top ∧ a < top ∧ b < top := by
  have hm : s.m ≤ 2^(input s) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_left _ 1).trans (input_q s)))
  obtain ⟨hx,hy⟩ := request_size s req
  obtain ⟨rem,hj,rfl,rfl⟩ := seen_spec hx st
  have pow : 2^j ≤ 2^s.q := Nat.pow_le_pow_right (by decide) hj
  have lq : 2^s.q ≤ 2^(input s) := Nat.pow_le_pow_right (by decide) (input_q s)
  have prod := Nat.mul_le_mul lq hy
  rw [←pow_add,show input s + (input s+1) = 2*input s+1 by omega] at prod
  have small : 2^(input s+1) ≤ 2^(2*input s+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have next := Nat.mul_le_mul_right y pow
  have p : 0 < 2^(input s) := by positivity
  dsimp only
  rw [pow_succ _ (2*input s+1)]
  rw [pow_succ] at small hy
  omega
end FinalT1.Cost
