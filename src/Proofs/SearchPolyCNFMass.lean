import SearchPolyCNFScope
import SearchPolyBase

namespace SharpFlow.Advice.Eliminate.SearchPoly.CNF

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers Sampling.Flexible
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

/-- Counting the actual representation, including two source references
per gate, the list cells, the return register and the visit counter. -/
theorem dump_mass {α : Type} {p : α → Prop} (g : Net α) (h : safe p g) (f : α → Ref)
    (atGate R : ℕ) (ok : ∀ a, p a → (ref (f a)).mass ≤ R)
    (space : atGate + g.size + 8 ≤ R) :
    (flatCode (dump g f atGate)).mass ≤ g.size * (2*R+2) + R + 2 := by
  induction g generalizing atGate with
  | ret x =>
    have k := ok x h
    change (W.pair .nil (ref (f x))).mass ≤ 0 * (2*R+2) + R + 2
    rw [W.mass,W.mass]
    omega
  | gate x y t ih =>
    rw [safe] at h
    rw [Net.size] at space ⊢
    have hx := ok x h.1
    have hy := ok y h.2.1
    have Q := ih h.2.2 (push (.inr atGate) f) (atGate+1) (by
      rintro (_ | z)
      · intro _
        simp only [push,ref,W.mass]
        have := Nat.log2_le_self atGate
        have := Nat.log2_le_self 1
        omega
      · exact ok z) (by omega)
    rw [Nat.succ_mul]
    simp only [dump,flatCode,codePair,codeList,List.map_cons,seq,W.mass] at Q ⊢
    omega

def R (xs : List Clause) := vars xs + 11*rows xs + 12

theorem input_mass (xs : List Clause) (t : Port) (h : narrow (vars xs) t) :
    (ref (.inl t)).mass ≤ R xs := by
  have hz := Nat.log2_le_self 0
  have ht := Nat.log2_le_self 2
  cases t with
  | key _ => exact False.elim h
  | lit x => simp only [ref,port,W.mass,R]; omega
  | bit i =>
    change i < vars xs at h
    have := Nat.log2_le_self i
    simp only [ref,port,W.mass,R]
    omega

def state (xs : List Clause) (i : ℕ) : W :=
  let t := partialWrite xs i
  W.pair (flatCode (flat t.out)) (.nat t.visits)

def capacity (xs : List Clause) :=
  let n := rows xs
  11*n*(2*R xs+2) + R xs + 2 + (1+n*(16+3*Work.block (11*n))) + 3

theorem block_mono {a b : ℕ} (h : a ≤ b) : Work.block a ≤ Work.block b := by
  unfold Work.block
  gcongr

theorem state_size (xs : List Clause) (i : ℕ) :
    (state xs i).mass ≤ capacity xs := by
  let js := (List.finRange (rows xs)).drop (rows xs - i)
  have hlen : js.length ≤ rows xs := by simp [js]
  have hw := Work.write_bound (a xs) (b xs) (c xs) js
  have gates : (partialWrite xs i).out.size ≤ 11 * rows xs :=
    hw.1.trans (Nat.mul_le_mul_left _ hlen)
  have fee : (partialWrite xs i).visits ≤ 1 + rows xs * (16 + 3*Work.block (11*rows xs)) :=
    hw.2.trans (Nat.add_le_add_left (Nat.mul_le_mul hlen (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (block_mono (Nat.mul_le_mul_left _ hlen))) _)) _)
  have bound := dump_mass _ (safe_written xs i) Sum.inl 0 (R xs) (input_mass xs)
    (by unfold R; omega)
  have size : (flatCode (flat (partialWrite xs i).out)).mass ≤
      11 * rows xs * (2*R xs + 2) + R xs + 2 :=
    bound.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ gates) _) _)
  have b := Nat.log2_le_self (partialWrite xs i).visits
  simp only [state,W.mass,capacity]
  omega

end SharpFlow.Advice.Eliminate.SearchPoly.CNF
