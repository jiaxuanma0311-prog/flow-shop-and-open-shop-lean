import JointPaperSeed
import RouteGraph
namespace FlowShop.CurrentPaths.Joint.Forest
open Seed Preorder FlowShop.Walk
open SharpFlow.Tests.Ports
noncomputable section
variable {U : Type} [Fintype U] [Nonempty U] {b P : ℕ}

def turns (P : ℕ) := (P^60-1).log2+1
abbrev PortString (P : ℕ) := Fin (turns P) → Fin (2^13)
theorem turn_range (hp : 2 ≤ P) : P^60 ≤ 2^turns P ∧ 2^turns P ≤ P^61 := by
  have x : 2 ≤ P^60 := hp.trans (Nat.le_self_pow (by decide) _)
  unfold turns
  constructor
  · have := Nat.lt_log2_self (n:=P^60-1)
    omega
  · rw [pow_succ]
    exact Nat.mul_le_mul ((Nat.log2_self_le (n:=P^60-1) (by omega)).trans (Nat.sub_le (P^60) 1)) hp

theorem walk_error (hp : 2 ≤ P) : (1/32:ℝ)^turns P ≤ 1/(P:ℝ)^300 := by
  have h : P^300 ≤ 32^turns P := calc
    _ = (P^60)^5 := by rw [← pow_mul]
    _ ≤ (2^turns P)^5 := Nat.pow_le_pow_left (turn_range hp).1 _
    _ = 32^turns P := by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

def Graph (U : Type) [Fintype U] :=
  ∃ A : U → U → ℕ, Regular A (2^13) ∧
    ∀ g, avg g = 0 → l2 (applyMatrix A (2^13) g) ≤ 2*Real.sqrt (2/((2^13:ℕ):ℝ))*l2 g

theorem port_string (hp : 2 ≤ P) (graph : Graph U) : Ports U (PortString P) P := by
  obtain ⟨A,regular,norm⟩ := graph
  obtain ⟨p,_,mix⟩ := from_graph regular norm
  let step := fun x i => p i x
  have perm (i) : Function.Bijective (fun x => step x i) := (p i).bijective
  exact ⟨follow step (turns P),permutes step perm _,fun f =>
    (mix_from_spectral step mix perm _ f).trans (walk_error hp)⟩

abbrev Toss (b : ℕ) := Alphabet (2^(b-1))
theorem toss_size (hb : 2 ≤ b) : Fintype.card (Toss b) = 2^b := by
  simp only [Toss,Alphabet,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  have h : 0 < 2^(b-1) := by positivity
  have k : 2^b = 2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  omega
set_option exponentiation.threshold 850 in
theorem alphabet_size (hp : 2 ≤ P) (hb : 2 ≤ b) :
    Fintype.card (Toss b × PortString P) ≤ P^(b+793) := by
  simp only [Fintype.card_prod,toss_size hb,PortString,Fintype.card_fun,Fintype.card_fin]
  rw [pow_add,←pow_mul,Nat.mul_comm 13,pow_mul]
  have k := Nat.pow_le_pow_left (turn_range hp).2 13
  rw [←pow_mul P] at k
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) k

theorem toss (hb : 2 ≤ b) (hp : 2 ≤ P) :
    Coins (Family.dyadic b P hb hp) (pick (2^(b-1))) := by
  refine exact_coins _ _ (by positivity) ?_
  change 1/(2:ℝ)^b = _
  rw [Nat.cast_pow,Nat.cast_ofNat,←pow_succ',Nat.sub_add_cancel (by omega)]
end
end FlowShop.CurrentPaths.Joint.Forest
