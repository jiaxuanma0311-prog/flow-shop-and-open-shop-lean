import T2.PathAllColumns

namespace FinalT2.Path.Replay
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence FlowShop.CurrentPaths.Joint

theorem first_low (j : ℕ) (v : Node) (x y : ℕ) :
    first j v (x+2^(25*j)*y) = first j v x := by
  induction j generalizing x v with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,add_comm _ 25,pow_add,Nat.mul_assoc,first,first]
    simp only [Node.gate,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2^25),ih]

abbrev Initial (P : ℕ) := Fin (2^(25*g P))
abbrev Common (P k : ℕ) := Fin (2^(depth P+k*freshBits P))
abbrev Picks (P : ℕ) := Fin cols → Fin (countRows P)

def pack (P k : ℕ) : (Initial P × Common P k) × Picks P ≃ Common P (k+1) :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodComm _ _).trans
    ((Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans
      finProdFinEquiv) (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr (by
        rw [countRows,←pow_mul,←pow_add,←pow_add];congr 1;rw [Nat.succ_mul];unfold freshBits;ring)))))

variable {P k : ℕ} (x : Initial P) (y : Common P k) (r : Picks P)

theorem pack_low : (pack P k ((x,y),r)).val =
    x.val + 2^(25*g P)*((finFunctionFinEquiv r).val+countRows P ^ cols * y.val) := rfl

theorem pack_high : (pack P k ((x,y),r)).val / 2^freshBits P = y.val := by
  have denom : 2^freshBits P = 2^(25*g P)*countRows P^cols := by
    rw [freshBits,pow_add,countRows,pow_mul 2 (13*walk P) cols]
  rw [pack_low,denom,←Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt x.isLt,Nat.zero_add,
    Nat.add_mul_div_left _ _ (by unfold countRows; positivity),
    Nat.div_eq_of_lt (finFunctionFinEquiv r).isLt,Nat.zero_add]

theorem packed_digit (i : Fin cols) :
    (pack P k ((x,y),r)).val / 2^(25*g P+13*walk P*i.val) % countRows P = (r i).val := by
  rw [pack_low,pow_add 2 (25*g P) (13*walk P*i.val),←Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt x.isLt,Nat.zero_add,
    show 2^(13*walk P*i.val) = countRows P^i.val by rw [countRows,pow_mul 2 (13*walk P) i.val]]
  have h : ∃ z, countRows P ^ cols * y.val = countRows P^i.val * (countRows P*z) := by
    refine ⟨countRows P^(cols-(i.val+1))*y.val,?_⟩
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_succ,←pow_add,
      Nat.add_sub_of_le i.isLt]
  obtain ⟨z,e⟩ := h
  rw [e,Nat.add_mul_div_left _ _ (by unfold countRows; positivity),Nat.add_mul_mod_self_left]
  exact congrArg (fun f : Picks P => (f i).val) (finFunctionFinEquiv.symm_apply_apply r)

#print axioms packed_digit
end FinalT2.Path.Replay
