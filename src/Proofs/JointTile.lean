import JointPlaced
namespace FlowShop.CurrentPaths.Joint.Forest
open Finset Seed Preorder Preorder.Meter
noncomputable section
variable {cfg : Config} {U V A W : Type} {T D d B : ℕ}
    {F : ℝ} {coin : A → Mode} {b : ℕ → Bool}
    [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]

theorem range_step (w : Word) (n : ℕ) :
    left w (n+1) = left (w ++ [false]) n ∧
    past (w ++ [false]) n = left (w ++ [true]) n ∧
    past w (n+1) = past (w ++ [true]) n := by
  simp only [left,past,idx_append,Bool.toNat_false,Bool.toNat_true,pow_succ]
  exact ⟨by ring,by ring,by ring⟩

def Layer (cfg : Config) (b : ℕ → Bool) (U : Type) [Fintype U] [Nonempty U]
    (D T B : ℕ) (F : ℝ) :=
  ∀ n j w a, n ≤ B → List.length w+n = D → b a = true →
    Built D T U F (left w n) (past w n) (grow cfg b n j w a)

theorem layer_zero (src : BitsSource U D) (one : 1 ≤ F) : Layer cfg b U D T 0 F := by
  intro n j w a h full _
  have : n = 0 := by omega
  subst n
  cases j with
  | zero => rw [grow]; exact leaf src _ _ full one
  | succ => rw [grow]; exact cut _ (by linarith)

def Countdown (b : ℕ → Bool) (a d : ℕ) :=
  b (a+d) = true ∧ ∀ i < d, b (a+i) = false

theorem Countdown.next {a : ℕ} (v : Countdown b a (d+1)) : Countdown b (a+1) d := by
  constructor
  · rw [show a+1+d = a+(d+1) by omega]; exact v.1
  · intro i h
    rw [show a+1+i = a+(i+1) by omega]; exact v.2 _ (by omega)

theorem fill (coins : Coins cfg coin) (src : BitsSource U D) (one : 1 ≤ F)
    (next : Layer cfg b U D T B F) (n j : ℕ) (w : Word) (a : ℕ)
    (bound : n ≤ B+d) (full : w.length+n = D) (waits : Countdown b a d) :
    Placed A U D T F d (left w n) (past w n) (grow cfg b n j w a) := by
  induction d generalizing n j w a with
  | zero =>
    exact (next n j w a bound full waits.1).place (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | succ d ih =>
    have lr : left w n ≤ past w n := Nat.mul_le_mul_right _ (Nat.le_succ _)
    cases j with
    | zero => rw [grow]; exact (leaf src n w full one).place lr
    | succ j =>
      cases n with
      | zero => rw [grow]; exact (cut _ (by linarith : 0 ≤ F)).place lr
      | succ n =>
        have child (i : Bool) : (w ++ [i]).length+n = D := by simp; omega
        have l := ih n j (w ++ [false]) (a+1) (by omega) (child _) waits.next
        have r := ih n (j+1) (w ++ [true]) (a+1) (by omega) (child _) waits.next
        obtain ⟨hl,hm,hr⟩ := range_step w n
        rw [hm] at l
        rw [grow,hl,hr,show b a = false from waits.2 0 (by omega)]
        exact Placed.combine coins rfl l r

def marks (g : ℕ) (a : ℕ) := decide (a % g = 0)
theorem countdown (a d : ℕ) (h : marks (d+1) a = true) :
    Countdown (marks (d+1)) (a+1) d := by
  have e : a % (d+1) = 0 := of_decide_eq_true h
  constructor
  · rw [marks,decide_eq_true_eq,show a+1+d = a+(d+1) by omega,Nat.add_mod,e]
    simp
  · intro i hi
    rw [marks,decide_eq_false_iff_not,show a+1+i = a+(i+1) by omega,Nat.add_mod,e,zero_add,
      Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    omega
end
end FlowShop.CurrentPaths.Joint.Forest
