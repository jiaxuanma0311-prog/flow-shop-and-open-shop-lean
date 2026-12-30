import T2.PathOrder
import T2.PathMass
import JointFamilyNew

namespace FinalT2.Path
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint FlowShop.CurrentPaths.Joint.Family
open SharpFlow.Window Finset
open scoped Classical
noncomputable section

abbrev Key (P : ℕ) := Fin (2^P.log2)
abbrev Residue (P : ℕ) := Fin (2^(2*depth P + blocks P * freshBits P))

def splitSeed (P : ℕ) : Key P × Residue P ≃ Fin (2^seedBits P) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr
    (by rw [←pow_add,seedBits,show 2*depth P+blocks P*freshBits P+P.log2 =
      P.log2 + 2*depth P + blocks P*freshBits P by omega])))

theorem chosen_key (P : ℕ) (k : Key P) (u : Residue P) :
    (splitSeed P (k,u)).val % 2^P.log2 = k.val := by
  change (k.val + 2^P.log2*u.val) % 2^P.log2 = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]

variable {P : ℕ}

theorem good_keys (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1)) (A : Finset (ℕ × ℕ))
    (pass : 7*Fintype.card (Fin (2^seedBits P)) ≤
      8*(univ.filter (fun w => Reads (path P hp port a w) A)).card) :
    (Fintype.card (Key P):ℝ)/2 ≤ Fintype.card (Good A (path P hp port a) (splitSeed P)) ∧
    P/4 ≤ (Fintype.card (Good A (path P hp port a) (splitSeed P)):ℝ) := by
  have m := many A (path P hp port a) (splitSeed P) pass
  have l : (P:ℝ) < (Fintype.card (Key P):ℝ)*2 := by
    rw [Fintype.card_fin]
    exact_mod_cast (show P < 2^P.log2*2 by rw [←pow_succ];exact Nat.lt_log2_self)
  exact ⟨m,by linarith⟩

theorem list_path (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1))
    (u : Fin (2^seedBits P)) :
    List.ofFn (path P hp port a u) = generated P hp port (4^a.val) u := by
  have e : (generated P hp port (4^a.val) u).length = 4^a.val :=
    pad_length (positions P (by omega : a.val ≤ P)) _
  apply List.ext_getElem
  · rw [List.length_ofFn,e]
  intro i h j
  rw [List.getElem_ofFn]
  rfl

def rawPass (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1))
    (A : Finset (ℕ × ℕ)) (k : Key P) :=
  (draw (Residue P)).E (fun u => Kernel.bit (4^a.val*P+1)
    (Greedy.run A (raw P hp port (4^a.val) (splitSeed P (k,u)).val)
      (0 : Clock (4^a.val*P))))

theorem good_raw (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1)) (ha : 1 ≤ a.val)
    (A : Finset (ℕ × ℕ)) (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ 4^a.val*P)
    (k : Good A (path P hp port a) (splitSeed P)) :
    3/4 ≤ rawPass P hp port a A k.val := by
  have le : 2 ≤ 4^a.val := le_trans (by decide : 2 ≤ 4^1)
    (Nat.pow_le_pow_right (by decide) ha)
  apply k.property.trans
  unfold rawPass score
  apply Law.mono
  intro u
  dsimp only [Kernel.bit]
  split
  · rename_i read
    have done := Greedy.finish A _ read rangeT
    rw [list_path] at done
    rw [if_pos (Nat.lt_of_le_of_lt (Greedy.sublist A (padded_subsequence hp port _ le _) le_rfl)
      done)]
  · split <;> norm_num

theorem conditional_success (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1)) (ha : 1 ≤ a.val)
    (A : Finset (ℕ × ℕ)) (rangeT : ∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ 4^a.val*P)
    (k : Good A (path P hp port a) (splitSeed P)) {p : ℝ} (pos : 0 < p) (le : p ≤ 1)
    (S : 2 ≤ ((4^a.val/2:ℕ):ℝ)*p) (f : ℕ → ℝ)
    (nn : ∀ i, 0 ≤ f i) (ub : ∀ i, f i ≤ 1)
    (dom : ∀ i, i+1 ≤ 4^a.val/2 → rawPass P hp port a A k.val ≤ f i) :
    1/2 ≤ ∑' i, geomAtom p i * f i := root_success pos le S f nn ub _
      (good_raw hp port a ha A rangeT k) dom

#print axioms good_keys
#print axioms good_raw
#print axioms conditional_success
end
end FinalT2.Path

