import T2.PathTable
namespace FinalT2.Path
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence Finset Real

variable {Q W D : ℕ}

def rows (Q : ℕ) : (n : ℕ) → List (Fin n → Fin Q)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange Q).flatMap fun a =>
    (rows Q n).map fun r => Fin.cons (α:=fun _ : Fin (n+1) => Fin Q) a r

theorem rows_full (x : Fin W → Fin Q) : x ∈ rows Q W := by
  induction W with
  | zero =>
    rw [rows,List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [rows,List.mem_flatMap]
    exact ⟨x 0,List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail x,ih _,Fin.cons_self_tail x⟩⟩

theorem rows_length (Q W : ℕ) : (rows Q W).length = Q^W := by
  induction W with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows, List.length_flatMap]
    simp [Function.comp_def, ih, pow_succ, mul_comm]

def runTest (d : Description (Fin Q) W D) (r : Fin W → Fin Q) :
    ℕ → Fin D → Bool
  | 0, x => d.2.1 x
  | n+1, x =>
    if h : n < W then runTest d r n (d.2.2 ⟨n,h⟩ x (r ⟨n,h⟩))
    else runTest d r n x

def test (d : Description (Fin Q) W D) (r : Fin W → Fin Q) := runTest d r W d.1

theorem test_eq [NeZero Q] (d : Description (Fin Q) W D) (r : Fin W → Fin Q) :
    value test d r = onRow (machine d) (extend r) W d.1 := by
  have aux (n : ℕ) (hn : n ≤ W) (x : Fin D) :
      ((runTest d r n x).toNat : ℝ) = onRow (machine d) (extend r) n x := by
    induction n generalizing x with
    | zero =>
      rw [runTest,onRow]
      simp only [machine]
      split <;> rename_i h
      · simp [h]
      · have e := Bool.eq_false_iff.mpr h
        simp [e]
    | succ n ih =>
      have h : n < W := hn
      rw [runTest, dif_pos h, onRow, ih (by omega)]
      simp only [machine,extend,dif_pos h]
  exact aux W le_rfl _

def table (Q W D d n : ℕ) [NeZero Q] :
    Fin n → Fin W → Fin Q := fill d (test (D:=D)) (fun _ => 0) (rows Q W) n

theorem good_table [NeZero Q] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (count : (Fintype.card (Description (Fin Q) W D):ℝ) ≤ exp (n * (1/(d:ℝ))^2 / 4)) :
    good (fun i => extend (table Q W D d n i)) W D (1/(d:ℝ)) := by
  intro S _ size p x
  obtain ⟨b,eq⟩ := represent size p x W
  have h := table_bound hd hn (test (Q:=Q) (W:=W) (D:=D)) (fun _ => 0)
    (rows Q W) rows_full count b
  have rt : value test b = fun r => onRow p (extend r) W x :=
    funext fun r => (test_eq b r).trans (eq (extend r))
  rw [rt, uniform_row] at h
  exact h

def denominator : ℕ := 100000

def root (P a : ℕ) (ha : a ≤ denominator) (hp : 2 ≤ P) : ℕ := Nat.find
  (show ∃ n : ℕ, P^a ≤ n^denominator from ⟨P,Nat.pow_le_pow_right (by omega) ha⟩)

theorem root_spec (P a : ℕ) (ha : a ≤ denominator) (hp : 2 ≤ P) :
    P^a ≤ (root P a ha hp)^denominator ∧ ∀ n : ℕ, P^a ≤ n^denominator → root P a ha hp ≤ n := by
  unfold root
  let u : ∃ n : ℕ, P^a ≤ n^denominator := ⟨P,Nat.pow_le_pow_right (by omega) ha⟩
  exact ⟨Nat.find_spec u,fun _ h => Nat.find_min' u h⟩
end FinalT2.Path

