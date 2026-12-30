import T2.PathRoot
import T2.PathCorrection

namespace FinalT2.Path.Reference
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint FlowShop.CurrentPaths.Joint.Kernel
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence Finset Real
noncomputable section

theorem choose_low (d k j b x y : ℕ) :
    choose d k j b (x + 2^d*y) = choose d k j b x := by
  induction d generalizing k b x with
  | zero => cases k <;> rfl
  | succ d ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [pow_succ',Nat.mul_assoc]
      simp only [choose,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      split <;> exact ih _ _ _

def spare (P : ℕ) := depth P + blocks P * freshBits P
abbrev Body (P : ℕ) := Fin (2^spare P)
abbrev Position (P : ℕ) := Fin (2^depth P)
def decompose (P : ℕ) : Body P × Position P ≃ Residue P :=
  finProdFinEquiv.trans (finCongr (by rw [←pow_add,spare];congr 1;omega))

theorem split_raw (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (s : ℕ)
    (k : Key P) (x : Position P) (u : Body P) :
    raw P hp port s (splitSeed P (k,decompose P (u,x))).val =
      match choose (depth P) k.val (initialJ s) 0 x.val with
      | none => []
      | some v => traverse P hp port (blocks P) v u.val (s/2) := by
  let z := (splitSeed P (k,decompose P (u,x))).val
  have h : z / 2^P.log2 = x.val + 2^depth P*u.val := by
    change (k.val + 2^P.log2 * (x.val + 2^depth P*u.val)) / 2^P.log2 = _
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt k.isLt,Nat.zero_add]
  have q : z / 2^(P.log2+depth P) = u.val := by
    rw [pow_add,←Nat.div_div_eq_div_mul,h,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt x.isLt,Nat.zero_add]
  unfold raw
  rw [chosen_key,h,q,choose_low]
  cases choose (depth P) k.val (initialJ s) 0 x.val <;> rfl

theorem root_compare (P : ℕ) (hp : 2 ≤ P) (port : PortMap)
    (a : Fin (P+1)) (A : Finset (ℕ × ℕ)) (k : Key P) (c : Parameters) (n : ℕ)
    (dom : ∀ x : Position P, ∀ v, choose (depth P) k.val (initialJ (4^a.val)) 0 x.val = some v →
      Dominates (clock (read (T:=4^a.val*P) A P c v.depth 0 v n))
        (genClock A P hp port (blocks P) v (4^a.val/2))) :
    rawPass P hp port a A k ≤
      success (experiment (T:=4^a.val*P) P (4^a.val) A c k) n := by
  rw [rawPass,drawE,mean_equiv (decompose P),mean_product,mean_commute,
    success,experiment,Law.bindE,drawE]
  apply mean_mono
  intro x
  simp only [split_raw]
  cases h : choose (depth P) k.val (initialJ (4^a.val)) 0 x.val with
  | none =>
    simp only [Greedy.run,mean_const,Law.ptE];exact le_rfl
  | some v =>
    have u := dom x v h 0 (4^a.val*P+1)
    rw [genClock,Law.mapE,drawE] at u
    exact u

#print axioms root_compare
end
end FinalT2.Path.Reference

