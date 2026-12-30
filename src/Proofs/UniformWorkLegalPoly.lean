import UniformWorkLegalDigits

namespace SharpFlow.Advice.Eliminate.UniformWork
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply.Work
open MatrixWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

namespace Legal

theorem nat_eq {a b : W → ℕ} (ha : m.poly fun x => W.nat (a x))
    (hb : m.poly fun x => W.nat (b x)) :
    m.poly fun x => W.bit (decide (a x = b x)) := by
  have t := m.eq ha hb
  simp only [W.nat.injEq] at t
  exact t

theorem poly_implies {f : W → Bool} {p : W → Prop} [DecidablePred p]
    (hf : m.poly fun x => W.bit (f x)) (hp : m.poly fun x => W.bit (decide (p x))) :
    m.poly fun x => W.bit (decide (f x = true → p x)) := by
  have t := m.either (m.neg hf) hp
  have u (x : W) : (!f x || decide (p x)) = decide (f x = true → p x) := by
    cases h : f x <;> simp
  simp only [W.ok,u] at t
  exact t

theorem all_poly {u : W → W} {p : W → W → Bool}
    (hu : m.poly u) (hp : m.poly fun x => W.bit (p x.fst x.snd)) :
    m.poly fun x => W.bit ((u x).list.all (p x)) := by
  have t := nat_eq (m.len (m.keep hu (m.neg hp))) (m.const (.nat 0))
  have e (x : W) : (u x).list.all (p x) =
      decide (((u x).list.filter fun y => !(p x y)).length = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,List.filter_eq_nil_iff]
  simp only [W.fst,W.snd,W.ok,list_seq] at t
  simp only [e]
  exact t

theorem any_poly {u : W → W} {p : W → W → Bool}
    (hu : m.poly u) (hp : m.poly fun x => W.bit (p x.fst x.snd)) :
    m.poly fun x => W.bit ((u x).list.any (p x)) := by
  have t := m.neg (all_poly (p:=fun x y => !(p x y)) hu (m.neg hp))
  have e (x : W) : (!((u x).list.all fun y => !(p x y))) = (u x).list.any (p x) := by
    simp [List.all_eq_not_any_not]
  simp only [W.ok,e] at t
  exact t

theorem flag_poly {u : W → W} (hu : m.poly u) (k : ℕ) :
    m.poly fun x => W.bit (flag (u x) k) := by
  have t := m.neg (m.neg (m.key (m.right hu) (m.const (.nat k)) (m.const .nil)))
  simp only [W.num,W.ok,Bool.not_not] at t
  exact t

theorem digit_poly (ops : CheckOps m) {p z a : W → W}
    (hp : m.poly p) (hz : m.poly z) (ha : m.poly a) :
    m.poly fun x => W.nat (digit (p x).num (z x).num (a x).list.length) := by
  have t := m.mod (m.div hz (check_power ops hp ha)) hp
  exact t

theorem test_poly (ops : CheckOps m) {p z r : W → W}
    (hp : m.poly p) (hz : m.poly z) (hr : m.poly r) :
    m.poly fun x => W.bit (test (p x).num (z x).num (r x)) := by
  have a := digit_poly ops hp hz (m.left (m.left hr))
  have b := digit_poly ops hp hz (m.left (m.right (m.left hr)))
  have c := digit_poly ops hp hz (m.right (m.right (m.left hr)))
  have one := m.const (.nat 1)
  have h₀ := poly_implies (flag_poly hr 0) (nat_eq (m.mod (m.mul a a) hp) a)
  have h₁ := poly_implies (flag_poly hr 1) (nat_eq c (m.mod (m.mul a b) hp))
  have h₂ := poly_implies (flag_poly hr 2) (nat_eq (m.mod (m.add b a) hp) one)
  have h₃ := poly_implies (flag_poly hr 3) (nat_eq b a)
  have h₄ := poly_implies (flag_poly hr 4) (nat_eq a one)
  have h₅ := poly_implies (flag_poly hr 5) (nat_eq a (m.const (.nat 0)))
  have answer := m.both (m.both (m.both (m.both (m.both h₀ h₁) h₂) h₃) h₄) h₅
  exact answer

end Legal
end SharpFlow.Advice.Eliminate.UniformWork

