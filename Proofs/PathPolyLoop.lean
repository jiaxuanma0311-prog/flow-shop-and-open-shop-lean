import PathPolyTransition
import PathPolyBounds
import PathPolyDeadline
import UniformWorkSlice
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open CheckWork

variable (e : Env)
theorem width_step (c : Cell) : (advance e c).length ≤ 2 := by
  cases c with
  | initial h k x y j n u =>
    cases k with
    | zero => simp [advance]
    | succ k =>
      cases h with
      | zero => simp [advance]
      | succ h => rw [advance]; split <;> exact Nat.le_succ 1
  | block h j x n u =>
    cases j with
    | zero => simp [advance]
    | succ j =>
      cases h with
      | zero => simp [advance]
      | succ h =>
        cases n with
        | zero => simp [advance]
        | succ => simp [advance]
  | inner h j x i w u d off =>
    cases d with
    | zero => simp [advance]
    | succ d =>
      cases j with
      | zero => simp [advance]
      | succ j =>
        cases h with
        | zero => simp [advance]
        | succ h =>
          simp only [advance,List.length_append]
          split <;> split <;> simp

theorem width_bound (c : Cell) (k : ℕ) : (levels e c k).length ≤ 2^k := by
  induction k with
  | zero => simp [levels]
  | succ k ih =>
    have mul (xs : List Cell) : (branch e xs).length ≤ xs.length*2 := by
      unfold branch
      induction xs with
      | nil => exact le_rfl
      | cons x xs hi =>
        have := width_step e x
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        omega
    rw [levels,pow_succ]
    exact (mul _).trans (Nat.mul_le_mul_right _ ih)

theorem level_charge {c : Cell} (init : fits e (code e c).mass c) (k : ℕ) :
    (coded e (levels e c k)).mass ≤
      2^k * (10*((code e c).mass+k*((world e).mass+12))+41)+1 := by
  have h : ∀ v ∈ levels e c k, fits e ((code e c).mass+k*((world e).mass+12)) v := by
    induction k with
    | zero => simpa only [levels,Nat.zero_mul,Nat.add_zero,List.mem_singleton,forall_eq] using init
    | succ t ih =>
      intro v hv
      obtain ⟨y,hy,b⟩ := List.mem_flatMap.mp hv
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact fit_step e (ih y hy) b
  let b := (code e c).mass+k*((world e).mass+12)
  have bound (xs : List Cell) (good : ∀ v ∈ xs, fits e b v) :
      (coded e xs).mass ≤ xs.length * (10*b+41) + 1 := by
    induction xs with
    | nil => simp [coded,seq,W.mass]
    | cons y ys ih =>
      have t := cell_bound e (good y (List.mem_cons_self ..))
      have p := ih fun z hz => good z (List.mem_cons_of_mem _ hz)
      simp only [coded,List.map_cons,seq,W.mass,List.length_cons,Nat.succ_mul] at p ⊢
      omega
  exact (bound _ h).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (width_bound _ _ _)) _)

theorem update (ops : CheckOps m) {env : W → Env}
    (worlds : m.poly (fun s => world (env s))) :
    ∃ f : W → W, m.poly f ∧ ∀ s i xs,
      f (.pair (.pair s (.nat i)) (coded (env s) xs)) = coded (env s) (branch (env s) xs) := by
  have base := m.compose (m.left (m.left (m.left m.identity))) worlds
  have step := m.compose (m.pair base (m.right m.identity)) (Expr.transition ops).poly
  refine ⟨_,m.flatten (m.map (m.right m.identity) step),?_⟩
  intro s i xs
  simp only [W.fst,W.snd,list_seq]
  have u (e : Env) (y : List Cell) :
      ((coded e y).list.map (fun c => (Expr.transition ops).run (.pair (world e) c))).flatMap W.list =
        (branch e y).map (code e) := by
    simp only [coded,list_seq,List.map_map,Function.comp_def,Expr.encoded,List.flatMap_map,
      List.map_flatMap,branch]
  exact congrArg seq (u _ _)

def tariff (n : ℕ) := n + n*(10*(n+n*(n+12))+41)+1

theorem tariff_small : Small tariff := by
  have small : Small (fun n => n) := Small.par.mono fun _ => by omega
  exact (small.add (small.mul (((Small.const 10).mul (small.add (small.mul
    (small.add (Small.const 12))))).add (Small.const 41)))).add (Small.const 1)

theorem compute (ops : CheckOps m) {env : W → Env} {start : W → Cell} {k : W → ℕ}
    (worlds : m.poly (fun s => world (env s)))
    (initial : m.poly (fun s => code (env s) (start s)))
    (init : ∀ s, fits (env s) (code (env s) (start s)).mass (start s))
    (clock : m.poly (fun s => W.nat (k s)))
    (size : m.poly (fun s => nums (List.range (2^k s))))
    (enough : ∀ s, rank (start s) ≤ k s) :
    m.poly (fun s => nums (answer (env s) (start s))) := by
  obtain ⟨step,ps,ok⟩ := update ops worlds
  have iter := ops.loop (n:=k) (F:=fun s i => coded (env s) (levels (env s) (start s) i))
    tariff_small (m.pair size (m.pair worlds initial)) clock
    (m.pair initial (m.const .nil)) ps
    (fun s i _ => ok s i _) (by
      intro s i hi
      let M := (W.pair (nums (List.range (2^k s))) (.pair (world (env s))
        (code (env s) (start s)))).mass
      have r := (nums (List.range (2^k s))).len_bound
      simp only [nums,list_seq,List.length_map,List.length_range] at r
      have b : 2^k s ≤ M := r.trans (by unfold M; simp only [W.mass,nums]; omega)
      have t : k s ≤ M := (Nat.lt_two_pow_self.le).trans b
      have hi' := hi.trans t
      have w : (world (env s)).mass ≤ M := by unfold M;simp only [W.mass];omega
      have u : (code (env s) (start s)).mass ≤ M := by unfold M;simp only [W.mass];omega
      apply (Nat.add_le_add t (level_charge _ (init s) i)).trans
      have small := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans b
      change M + _ ≤ M + M*(10*(M+M*(M+12))+41)+1
      rw [←Nat.add_assoc]
      gcongr)
  have q := m.map iter (Expr.result m).poly
  apply native_congr q
  intro s
  rw [← projected (env s) (start s) (k s) (enough s)]
  simp only [coded,list_seq,List.map_map,Function.comp_def,nums]
  apply congrArg seq
  apply List.map_congr_left
  intro v hv
  have a := deadline (env s) (start s) (k s) v hv
  have := enough s
  have b : rank v = 0 := by omega
  cases v with
  | initial | inner => simp only [rank] at b; omega
  | block h j x n u => rfl

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
