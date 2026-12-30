import PathWorkCost
import PathWorkPad
import PathWorkInput
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- A node of the plan is written once. The counts exclude activation and
    scanning, already charged in tile and traverse. -/
def nodes : Plan → ℕ
  | .cut => 1
  | .leaf _ _ => 1
  | .fork l r => nodes l + nodes r + 1

theorem nodes_bound {p h} (ok : Height h p) : nodes p + 1 ≤ 2^(h+1) := by
  induction ok with
  | cut h | leaf h _ => exact Nat.le_self_pow (by omega) _
  | @fork h l r _ _ ih jh =>
    rw [nodes,pow_succ _ (h+1)]
    omega

/-- Count a test, shift, prefix update and recursion at each head bit. -/
def headFee (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | h, 0, x, _ => 16 + 16 * nodes (plant h j x)
  | 0, _+1, _, _ => 32
  | h+1, k+1, x, y => 16 +
    if y%2 = 1 then headFee j h (k+1) (2*x+1) (y/2)
    else headFee j h k (2*x) (y/2)

theorem head_fee (j h k x y : ℕ) : headFee j h k x y ≤ 32*2^(h+1) := by
  induction h generalizing k x y with
  | zero =>
    cases k with
    | zero => rw [headFee]; have := nodes_bound (plant_height 0 j x);omega
    | succ => rw [headFee];decide
  | succ h ih =>
    cases k with
    | zero => rw [headFee]; have := nodes_bound (plant_height (h+1) j x);omega
    | succ k =>
      rw [headFee,pow_succ _ (h+1)]
      have small : 0 < 2^(h+1) := by positivity
      split
      · have := ih (k+1) (2*x+1) (y/2);omega
      · have := ih k (2*x) (y/2);omega

/-- The two powers of two and the three other powers in one integer
    comparison are computed by repeated multiplication. -/
def testFee (b a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*b+a+2*n+24) +
    if 4*(2^b+2)^n ≤ 4^a*(2^b)^n then 0 else testFee b a n
theorem test_fee (b P e N : ℕ) :
    testFee b (P-e) N ≤ N*(2*b+P+2*N+32) := by
  induction N with
  | zero => simp [testFee]
  | succ n ih =>
    rw [testFee,Nat.succ_mul n]
    have v : n * (2*b+P+2*n+32) ≤ n*(2*b+P+2*(n+1)+32) :=
      Nat.mul_le_mul_left _ (by omega)
    split <;> omega

def probes (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => if x = y then 1 else 1+probes x ys
theorem probe_bound (x : ℕ) (xs : List ℕ) : probes x xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => rw [probes,List.length_cons];split <;> omega

def fillFee (r : List ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (16+8*probes x r)+fillFee r xs
theorem fill_fee (r xs : List ℕ) : fillFee r xs ≤ (16+8*r.length)*xs.length := by
  induction xs with
  | nil => simp [fillFee]
  | cons x xs ih =>
    rw [fillFee,List.length_cons,Nat.mul_succ]
    have := probe_bound x r
    omega

def oneFee (b P : ℕ) :=
  let J := 2^depth b P
  rawFee b P + 64*(b+P+depth b P+1) + 12*(J+1) + (16+8*J)*J
def rowFee (b P : ℕ) :=
  2^seedSize b P*oneFee b P + 32*(2^seedSize b P) + 128*(seedSize b P+b+P+2000)
def total (b P : ℕ) := P*rowFee b P + 32*(P+1)

theorem sum_bound {X : Type} {B : ℕ} (xs : List X) (f : X → ℕ) (h : ∀ x, f x ≤ B) :
    (xs.map f).sum ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h _) ih).trans_eq (Nat.add_comm _ _)

theorem one_fee (a : Input) (b P e z : ℕ) (hp : 2 ≤ P) :
    (finished a b P e z).fee ≤ oneFee b P := by
  obtain ⟨len,f⟩ := produce_fee a b P e z hp
  have t := (List.take_sublist (4^(P-e)) (produce a b P e z).xs).length_le.trans len
  simp only [finished,oneFee]
  gcongr

theorem row_fee (a : Input) (b P e : ℕ) (hp : 2 ≤ P) : (line a b P e).2 ≤ rowFee b P := by
  simp only [line,rowFee,List.map_map]
  have h := sum_bound (List.range (2^seedSize b P)) (Work.fee ∘ finished a b P e)
    (fun z => one_fee a b P e z hp)
  rw [List.length_range] at h
  omega

theorem enumerate_fee (a : Input) (b P : ℕ) (hp : 2 ≤ P) :
    (enumerate a b P).2 ≤ total b P := by
  simp only [enumerate,total,List.map_map]
  have h := sum_bound (List.range P) (Prod.snd ∘ line a b P) (fun e => row_fee a b P e hp)
  rw [List.length_range] at h
  exact Nat.add_le_add_right h _

/-- The only tests on large integers. Both sides have at most
    3 + 2P + (b+2)D bits. -/
theorem compare_bits (b P e n : ℕ) (hn : n < 2*2^b*P) :
    max (4*(2^b+2)^n) (4^(P-e)*(2^b)^n) < 2^(3+2*P+(b+2)*depth b P) := by
  have dep : n ≤ depth b P := by unfold depth; exact hn.le.trans (Nat.mul_le_mul_right _ (by omega))
  have base : 2^b+2 ≤ 2^(b+2) := by
    rw [pow_add]
    have : 0 < 2^b := by positivity
    omega
  apply lt_of_le_of_lt (b:=2^(2+2*P)*(2^(b+2))^depth b P)
  · apply max_le
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2+2*P))
        ((Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (by positivity) dep))
    · rw [show (4:ℕ) = 2^2 by rfl,←pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        ((Nat.pow_le_pow_left (le_trans (Nat.le_add_right _ _) base) _).trans
          (Nat.pow_le_pow_right (by positivity) dep))
  · rw [←pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
end PathWork
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000


def coeff (b : ℕ) := 1+2*depthFactor (2^b)+2*(depthFactor (2^b)+1)*(b+793+1000)

theorem linear (b P : ℕ) (hp : 2 ≤ P) : seedSize b P ≤ coeff b * P :=
  branch_linear _ _ _ hp

theorem size_depth (b P : ℕ) : depth b P ≤ seedSize b P := by unfold seedSize;omega
theorem size_rows (b P : ℕ) : rowsize b P ≤ seedSize b P := by
  have x : 1 ≤ blocks b P := Nat.succ_pos _
  exact le_trans (Nat.le_mul_of_pos_left _ x) (Nat.le_add_left _ _)
theorem graph_size_le {b P i : ℕ} (hi : i < blocks b P) :
    graphSize b P i ≤ 2^seedSize b P := by
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right (rowsize b P) hi.le
  unfold seedSize; omega

/-- Explicit constants, closed under sums and products. -/
structure Exp (f : ℕ → ℕ) where
  c : ℕ
  ok : ∀ P, 2 ≤ P → f P ≤ 2^(c*P)

namespace Exp
variable {f g : ℕ → ℕ}
def num (x : ℕ) : Exp (fun _ => x) :=
  ⟨x,fun P hp => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))⟩
def idn : Exp (fun P => P) :=
  ⟨1,fun P _ => by rw [one_mul]; exact Nat.lt_two_pow_self.le⟩
def mul (x : Exp f) (y : Exp g) : Exp (fun P => f P*g P) :=
  ⟨x.c+y.c,fun P hp => by
    rw [Nat.add_mul,pow_add]
    exact Nat.mul_le_mul (x.ok _ hp) (y.ok _ hp)⟩
def add (x : Exp f) (y : Exp g) : Exp (fun P => f P+g P) :=
  ⟨max x.c y.c + 1,fun P hp => by
    have a := (x.ok _ hp).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right P (le_max_left x.c y.c)))
    have b := (y.ok _ hp).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right P (le_max_right x.c y.c)))
    apply (Nat.add_le_add a b).trans
    rw [←Nat.mul_two,←pow_succ,Nat.add_mul,one_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)⟩
def pow (x : Exp f) (k : ℕ) : Exp (fun P => f P^k) :=
  ⟨k*x.c,fun P hp => by
    rw [Nat.mul_assoc,Nat.mul_comm k,pow_mul]
    exact Nat.pow_le_pow_left (x.ok _ hp) _⟩
def sub (x : Exp f) (h : ∀ P, 2 ≤ P → g P ≤ f P) : Exp g :=
  ⟨x.c,fun P hp => (h P hp).trans (x.ok _ hp)⟩
def count (b : ℕ) : Exp (fun P => 2^seedSize b P) :=
  ⟨coeff b,fun P hp => Nat.pow_le_pow_right (by decide) (linear b P hp)⟩
def limit (b : ℕ) : Exp (seedSize b) :=
  (count b).sub fun _ _ => Nat.lt_two_pow_self.le
def addresses (b : ℕ) : Exp (fun P => 2^depth b P) :=
  (count b).sub fun P _ => Nat.pow_le_pow_right (by decide) (size_depth _ P)
def dep (b : ℕ) : Exp (depth b) :=
  (limit b).sub fun _ _ => size_depth _ _
def stack (b : ℕ) : Exp (blocks b) :=
  ((dep b).add (num 1)).sub fun _ _ => Nat.succ_le_succ (Nat.div_le_self _ _)
def rolls (b : ℕ) : Exp (fun P => blocks b P*rowsize b P) :=
  (limit b).sub fun _ _ => Nat.le_add_left _ _
def steps : Exp turnsCount :=
  (idn.pow 61).sub fun _ hp => Nat.lt_two_pow_self.le.trans (turn_range hp).2
def log : Exp Nat.log2 := idn.sub fun P _ => Nat.log2_le_self P

def perNode (b : ℕ) : Exp (unit b) :=
  ((((((num 16).mul steps).add log).add (dep b)).add (rolls b)).add
    ((num 4).mul (addresses b))).add (num 100)

def raw (b : ℕ) : Exp (rawFee b) :=
  let N := (num (2*2^b)).mul idn
  let init := (num 128).mul (((((num b).add idn).add (dep b)).add (rolls b)).add (num 2000))
  let power := N.mul (((((num (2*b)).add idn).add ((num 2).mul N))).add (num 32))
  let nodes : Exp (fun P => 2^(depth b P+1)) :=
    ((addresses b).mul (num 2)).sub (by intro P _; rw [pow_succ])
  ((addresses b).mul ((num 4).mul (perNode b))).add ((init.add power).add ((num 32).mul nodes))

def single (b : ℕ) : Exp (oneFee b) :=
  let J := addresses b
  let h := (num 64).mul ((((num b).add idn).add (dep b)).add (num 1))
  let l := (num 12).mul (J.add (num 1))
  (((raw b).add h).add l).add (((num 16).add ((num 8).mul J)).mul J)

def row (b : ℕ) : Exp (rowFee b) :=
  let init := (num 128).mul ((((limit b).add (num b)).add idn).add (num 2000))
  (((count b).mul (single b)).add ((num 32).mul (count b))).add init
def all (b : ℕ) : Exp (total b) :=
  (idn.mul (row b)).add ((num 32).mul (idn.add (num 1)))

end Exp

theorem all_fee (a : Input) (b P : ℕ) (hp : 2 ≤ P) :
    (enumerate a b P).2 ≤ 2^((Exp.all b).c*P) :=
  (enumerate_fee a b P hp).trans ((Exp.all b).ok P hp)
end PathWork

namespace PathWork
open SharpFlow.Tests.Ports.Numbered
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def buildFee (H : Provider) (b P : ℕ) :=
  let Z := 2^seedSize b P
  let cache := (H.constant+136)*(Z+2^13+1)^(H.exponent+8)
  let one := cache + 64*2^13*(Z+1) + 128*(b+P+seedSize b P+2000)
  let rows := 2^rowsize b P * (2*P+1) * (32*turnsCount P+64)
  blocks b P * one + rows + 128*(b+P+seedSize b P+2000)

def cacheFee (H : Provider) (b P i : ℕ) :=
  (compile H (graphSize b P i) (2^13)).2 + 64*2^13*(graphSize b P i + 1) +
    128*(b+P+seedSize b P+2000)

def inputFee (H : Provider) (b P : ℕ) :=
  let fee := ((List.finRange (blocks b P)).map fun i => cacheFee H b P i.val).sum
  fee + 2^rowsize b P * ((2^(P.log2+1)-1)+1) * (32*turnsCount P+64) +
    128*(b+P+seedSize b P+2000)

theorem fee_inputs (H : Provider) (b P : ℕ) (hp : 2 ≤ P) :
    inputFee H b P ≤ buildFee H b P := by
  let Z := 2^seedSize b P
  let c := (H.constant+136)*(Z+2^13+1)^(H.exponent+8)
  let one := c + 64*2^13*(Z+1) + 128*(b+P+seedSize b P+2000)
  have per (i : Fin (blocks b P)) : cacheFee H b P i.val ≤ one := by
    have lim := graph_size_le i.isLt
    have v := fee H fixedOk.1 fixedOk.2 (graphSize b P i.val)
    have u : (compile H (graphSize b P i.val) (2^13)).2 ≤ c := by
      refine v.trans ?_
      unfold c Z
      gcongr
    exact Nat.add_le_add_right (Nat.add_le_add u (Nat.mul_le_mul_left _ (Nat.succ_le_succ lim))) _
  have all := sum_bound (List.finRange _) _ per
  rw [List.length_finRange] at all
  have w := FlowShop.CurrentPaths.Seed.Existence.width_lt P hp
  exact Nat.add_le_add_right (Nat.add_le_add all
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ w.le)))) _

def copyFee (b P : ℕ) := 16*(P+1)*(2^seedSize b P+1)*(2^depth b P+1)

namespace Exp
def inputs (H : Provider) (b : ℕ) : Exp (buildFee H b) :=
  let size := (((count b).add (num (2^13))).add (num 1))
  let cache := (num (H.constant+136)).mul (size.pow (H.exponent+8))
  let init := (num 128).mul ((((num b).add idn).add (limit b)).add (num 2000))
  let one := (cache.add ((num (64*2^13)).mul ((count b).add (num 1)))).add init
  let r : Exp (fun P => 2^rowsize b P) :=
    (count b).sub fun _ _ => Nat.pow_le_pow_right (by decide) (size_rows _ _)
  let rows := (r.mul (((num 2).mul idn).add (num 1))).mul (((num 32).mul steps).add (num 64))
  (((stack b).mul one).add rows).add init

def copy (b : ℕ) : Exp (copyFee b) :=
  (((num 16).mul (idn.add (num 1))).mul ((count b).add (num 1))).mul
    ((addresses b).add (num 1))

def complete (H : Provider) (b : ℕ) : Exp (fun P => buildFee H b P + total b P + copyFee b P) :=
  ((inputs H b).add (all b)).add (copy b)
end Exp
end PathWork
