import T2.RankState
namespace FinalT2.Rank
open SharpFlow FlowShop SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork UniformWork.Quoting Wiring.Threshold Wiring.Threshold.ArrayPlan
set_option maxHeartbeats 720000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 7100

variable {D : Class} {M : Native D}

open CheckWork

theorem seq_len {α : Type} (L : List α) (f : α → W) (c : ℕ)
    (h : ∀ i ∈ L, (f i).mass ≤ c) :
    (seq (L.map f)).mass ≤ L.length * (c+1) + 1 := by
  induction L with
  | nil => simp [seq,W.mass]
  | cons a L ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,seq,W.mass,List.length_cons,Nat.succ_mul]
    omega

def cap (s : W) := W.pair s.fst (row s.fst 0)
def ticks (s : W) := rows s * njobs s
def budget (x : ℕ) := x^2 + (x * ((x * ((x^2 * bound x + 6) + 1) + 1) + 1) + 1)

theorem budget_small : Small budget := by
  have a : Small (fun x => x) := Small.par.mono (fun x => by omega)
  have b : Small bound :=
    ((((a.pow 2).add (Small.const 1)).mul a).add (Small.const 1))
  have c := ((a.pow 2).mul b).add (Small.const 6)
  have r := (a.mul (c.add (Small.const 1))).add (Small.const 1)
  exact (a.pow 2).add ((a.mul (r.add (Small.const 1))).add (Small.const 1))

theorem bound_mono {m n : ℕ} (h : m ≤ n) : bound m ≤ bound n :=
  Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_left h 2) 1) h) 1

theorem clock (s : W) (k : ℕ) (hk : k ≤ ticks s) :
    ticks s + (current s k).mass ≤ budget (cap s).mass := by
  let x := (cap s).mass
  have hm : rows s ≤ x := ((cap s).fst.len_bound).trans (cap s).fst_bound
  have hn : njobs s ≤ x := ((cap s).snd.len_bound).trans (cap s).snd_bound
  have hmn : ticks s ≤ x^2 := by rw [pow_two]; exact Nat.mul_le_mul hm hn
  have bd : ∀ i j, i < rows s → j < njobs s → cost s.fst i j ≤ bound (rows s) :=
    fun _ _ _ _ => min_le_right _ _
  have val (i j : ℕ) (hi : i < rows s) (hj : j < njobs s) :
      state s k i j ≤ x^2 * bound x :=
    (Order.steps_bound bd _ k i j hi hj).trans (Nat.mul_le_mul (hk.trans hmn) (bound_mono hm))
  apply Nat.add_le_add hmn
  unfold current intTable ArrayPlan.table
  refine le_trans (seq_len _ _ (x * ((x^2 * bound x + 6) + 1) + 1) ?_) ?_
  · intro i hi
    refine le_trans (seq_len _ _ (x^2 * bound x + 6) ?_) ?_
    · intro j hj
      have hb := (Nat.log2_le_self _).trans (val i j (List.mem_range.mp hi) (List.mem_range.mp hj))
      have h1 := Nat.log2_le_self 1
      simp only [W.mass]
      omega
    · rw [List.length_range]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1
  · rw [List.length_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1

def execute (s : W) := current s (ticks s)

theorem execute_poly (ops : CheckOps M) : M.poly execute := by
  have a := M.left M.identity
  have b := row_poly a (M.const (.nat 0))
  have it : M.poly (fun s => W.nat (ticks s)) := M.mul (M.len a) (M.len b)
  have zero : M.poly (fun s => current s 0) :=
    intTable_poly (r:=fun _ _ _ => 0) a b (M.const (.nat 0))
  exact ops.loop (n:=ticks) (F:=current) (cap:=cap) budget_small (M.pair a b) it
    zero (update_poly M) (fun s i _ => update_eq s i) clock

#print axioms execute_poly
end FinalT2.Rank
