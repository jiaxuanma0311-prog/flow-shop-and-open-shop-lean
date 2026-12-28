import GamePolyIndex
import UniformWorkCheckDim
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork CheckWork
inductive Shape
  | flag
  | nat
  | list (a : Shape)
  | pair (a b : Shape)

namespace Shape

/-- Truncate arbitrary raw words before reusing them as loop states.
    The number of nested list dimensions is fixed by the table format. -/
def clip : Shape → ℕ → W → W
  | .flag, _, w => .bit w.ok
  | .nat, n, w => .nat (min w.num n)
  | .list a, n, w => seq ((w.list.take n).map (a.clip n))
  | .pair a b, n, w => .pair (a.clip n w.fst) (b.clip n w.snd)

def size : Shape → ℕ → ℕ
  | .flag, _ => 1
  | .nat, n => n+2
  | .list a, n => n*(a.size n+1)+1
  | .pair a b, n => a.size n + b.size n + 1

theorem small {n : ℕ → ℕ} (hn : Small n) (a : Shape) :
    Small fun k => a.size (n k) := by
  induction a with
  | flag => exact Small.const 1
  | nat => exact hn.add (Small.const 2)
  | list a ih => exact (hn.mul (ih.add (Small.const 1))).add (Small.const 1)
  | pair a b ih jh => exact (ih.add jh).add (Small.const 1)

theorem list_mass (xs : List W) (f : W → W) (q : ℕ) (h : ∀ w, (f w).mass ≤ q) :
    (seq (xs.map f)).mass ≤ xs.length*(q+1)+1 := by
  induction xs with
  | nil => simp [seq,W.mass]
  | cons s l ih =>
    simp only [List.map_cons,seq,W.mass,List.length_cons,Nat.succ_mul]
    have := h s
    omega

theorem mass (a : Shape) (n : ℕ) (w : W) : (a.clip n w).mass ≤ a.size n := by
  induction a generalizing w with
  | flag => exact le_rfl
  | nat => exact Nat.add_le_add_right ((Nat.log2_le_self _).trans (min_le_right _ _)) _
  | list a ih =>
    refine (list_mass (w.list.take n) _ _ ih).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ ?_) _)
    simp only [List.length_take]
    exact min_le_left _ _
  | pair a b ih jh => exact Nat.add_le_add_right (Nat.add_le_add (ih w.fst) (jh w.snd)) _

theorem poly {D : Class} {m : Native D} {n : W → ℕ} {w : W → W}
    (hn : m.poly (fun s => W.nat (n s))) (hw : m.poly w) (a : Shape) :
    m.poly (fun s => a.clip (n s) (w s)) := by
  induction a generalizing n w with
  | flag =>
    simpa only [clip,W.ok,Bool.not_not] using m.neg (m.neg hw)
  | nat =>
    have z := m.add hw (m.const (.nat 0))
    have t := m.branch (m.le hw hn) z hn
    have u (i : ℕ) : (W.nat i).num = i := rfl
    simp only [W.ok,u,decide_eq_true_eq,Nat.add_zero,←apply_ite W.nat,←min_def] at t
    exact t
  | list a ih =>
    have t := m.map (slice_take hw hn) (ih (n:=fun s => n s.fst) (pre hn) (m.right m.identity))
    simp only [list_seq,W.num,W.fst,W.snd] at t
    exact t
  | pair a b ih jh => exact m.pair (ih hn (m.left hw)) (jh hn (m.right hw))

theorem literal {j n : ℕ} (h : j ≤ n) : nat.clip n (.nat j) = .nat j :=
  congrArg W.nat (min_eq_left h)

theorem tab_exact {A : Type} {a : Shape} {n : ℕ} {i : Work.Index A} {f : A → W}
    (long : i.items.length ≤ n) (h : ∀ x, a.clip n (f x) = f x) :
    (list a).clip n (tab i f) = tab i f := by
  rw [clip,tab_list,List.take_of_length_le (by simpa using long),List.map_map]
  exact congrArg seq (List.map_congr_left fun x _ => h x)

theorem ids_exact {j n : ℕ} (h : j ≤ n) : (list nat).clip n (ids j) = ids j := by
  rw [clip,ids_list,List.take_of_length_le (by simpa using h),List.map_map]
  exact congrArg seq (List.map_congr_left fun _ hx => literal (le_trans (List.mem_range.mp hx).le h))

theorem pair_exact {a b : Shape} {u v : W} {n : ℕ}
    (h : a.clip n u = u) (k : b.clip n v = v) :
    (pair a b).clip n (.pair u v) = .pair u v :=
  congrArg₂ W.pair h k

def gate := pair (list (list (list flag))) (pair (list (list flag)) (pair (list (list flag))
  (pair (list flag) (list flag))))
def ids6 := pair (list nat) (pair (list nat) (pair (list nat)
  (pair (list nat) (pair (list nat) (list nat)))))
def stage := pair ids6 (pair nat (pair (list (pair nat (pair nat (list nat))))
  (pair (list (list flag)) (list gate))))

theorem gate_exact {I : Type} {N : FlowShop.Game.Projection.Net I} (i : Work.Index I)
    (g : Build.Mask N) {n : ℕ} (h : i.items.length ≤ n) :
    gate.clip n (gateTable i g) = gateTable i g := by
  exact pair_exact (tab_exact h fun _ => tab_exact h fun _ => tab_exact h fun _ => rfl)
    (pair_exact (tab_exact h fun _ => tab_exact h fun _ => rfl)
      (pair_exact (tab_exact h fun _ => tab_exact h fun _ => rfl)
        (pair_exact (tab_exact h fun _ => rfl) (tab_exact h fun _ => rfl))))

end Shape

end SharpFlow.Advice.Eliminate.GamePoly
