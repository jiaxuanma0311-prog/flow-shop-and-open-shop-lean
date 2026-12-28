import CurrentCostOpenNative
import CheckWorkProgram

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open CheckWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D : Class} {m : Native D}

/-- Generic bounded recursion on notation, in the explicit tree encoding
of Registers.W. See P. Clote, *Computation Models and Function Algebras*,
§3.2, Definition 3.18 and Theorem 3.19 (Cobham), p. 27,
https://bioinformatics.bc.edu/clotelab/pub/cloteHandbookRecTheory.pdf#page=27.
Use a unary clock of n(s) symbols, freeze after n(s) if given more
symbols, and use prefix length as the counter. The clock and the
entire intermediate tree have polynomial length in the explicit
output of cap. A bound on their encoding as integers is thus obtained
by shifting 1 by a fixed polynomial in that length. The initial
state, update, cap and n are fixed polynomial-time functions. -/
structure CheckOps (m : Native D) : Prop where
  loop : ∀ {n : W → Nat} {F : W → Nat → W} {step cap : W → W}
    {b : Nat → Nat}, Small b → m.poly cap → m.poly (fun s => W.nat (n s)) →
    m.poly (fun s => F s 0) → m.poly step →
    (∀ s i, i < n s → step (.pair (.pair s (.nat i)) (F s i)) = F s (i+1)) →
    (∀ s i, i ≤ n s → n s + (F s i).mass ≤ b (cap s).mass) →
    m.poly (fun s => F s (n s))

private theorem power_log_bound (n k : Nat) :
    (n^k).log2 ≤ k*(n.log2+1) := by
  induction k with
  | zero => simpa only [Nat.pow_zero,Nat.zero_mul] using (Nat.le_of_lt_succ ((Nat.log2_lt (by decide : 1 ≠ 0)).mpr (by decide : 1 < 2^(0+1))))
  | succ k ih =>
    rw [Nat.pow_succ,Nat.succ_mul]
    have u := log_mul (n^k) n
    omega

theorem check_power (h : CheckOps m) {u v : W → W} (hu : m.poly u) (hv : m.poly v) :
    m.poly (fun s => W.nat ((u s).num ^ (v s).list.length)) := by
  refine h.loop (n:=fun s => (v s).list.length) (F:=fun s i => .nat ((u s).num ^ i))
    (Small.par.add ((Small.par.mul Small.par).add (Small.const 2)))
    (m.pair hu hv) (m.len hv) (by simp only [Nat.pow_zero]; exact m.const (.nat 1))
    (m.mul (m.right m.identity) (m.compose (m.left (m.left m.identity)) hu)) ?_ ?_
  · intro s i _
    simp only [W.fst,W.snd,W.num,Nat.pow_succ]
  · intro s i hi
    change i ≤ (v s).list.length at hi
    have e := (v s).len_bound
    have p := (u s).numeric
    have q := Nat.mul_le_mul (show i ≤ (u s).mass+(v s).mass+1+2 by omega)
      (show (u s).num.log2+1 ≤ (u s).mass+(v s).mass+1+2 by omega)
    have r := power_log_bound (u s).num i
    simp only [W.mass]
    omega

theorem check_pow (h : CheckOps m) {u : W → W} (hu : m.poly u) :
    m.poly (fun s => W.nat (2^(u s).list.length)) :=
  check_power h (m.const (.nat 2)) hu

end SharpFlow.Advice.Eliminate.UniformWork
