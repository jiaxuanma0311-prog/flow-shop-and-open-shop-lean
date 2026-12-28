import PathWorkCode
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

noncomputable section

/-- The root tape uses low bits first. Uniform suffix numbers use high bits first. -/
def headCode : (n : ℕ) → Bits n ≃ Fin (2^n)
  | 0 => ⟨fun _ => 0,fun _ => Fin.elim0,fun _ => Subsingleton.elim _ _,fun i => Fin.ext (by have h := i.isLt; norm_num at h ⊢)⟩
  | n+1 =>
    (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm |>.trans
    ((Equiv.prodComm _ _).trans (((headCode n).prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm))))

def endCode : (n : ℕ) → Bits n ≃ Fin (2^n)
  | 0 => headCode 0
  | n+1 =>
    (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm |>.trans
    ((finTwoEquiv.symm.prodCongr (endCode n)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)))

theorem head_step (n : ℕ) (x : Bits (n+1)) :
    (headCode _ x).val = (x 0).toNat + 2*(headCode n (fun i => x i.succ)).val := by
  rw [headCode]
  change (finTwoEquiv.symm (x 0)).val + _ = _
  cases h : x 0 <;> rfl

theorem end_step (n : ℕ) (x : Bits (n+1)) :
    (endCode _ x).val = (endCode n (fun i => x i.succ)).val + 2^n*(x 0).toNat := by
  rw [endCode]
  change _ + 2^n*(finTwoEquiv.symm (x 0)).val = _
  cases h : x 0 <;> rfl

theorem appended (h : ℕ) (x : Bits h) (w : Word) :
    idx (Forest.extend h w x) = idx w * 2^h + (endCode h x).val := by
  induction h generalizing w with
  | zero => simp [Forest.extend,endCode,headCode]
  | succ n ih =>
    rw [Forest.extend,ih,idx_append,end_step,pow_succ]
    ring

variable {D r : ℕ}
abbrev Level (D r i : ℕ) := (Forest.chain D (Bits r) i).U

def code (D r : ℕ) : (i : ℕ) → Level D r i ≃ Fin (2^(D+i*r))
  | 0 => (endCode D).trans (finCongr (by simp))
  | n+1 =>
    (Equiv.prodComm (Level D r n) (Bits r)).trans
      (((endCode r).prodCongr (code D r n)).trans
        (finProdFinEquiv.trans (finCongr (by rw [←pow_add,Nat.succ_mul];congr 1;omega))))

theorem code_step (n : ℕ) (u : Level D r n) (w : Bits r) :
    (code D r (n+1) (u,w)).val = (code D r n u).val + 2^(D+n*r)*(endCode r w).val := by
  rw [code]
  rfl

theorem code_split (n : ℕ) (u : Level D r n) (w : Bits r) :
    (code D r (n+1) (u,w)).val / 2^(D+n*r) = (endCode r w).val ∧
    (code D r (n+1) (u,w)).val % 2^(D+n*r) = (code D r n u).val := by
  rw [code_step,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (code D r n u).isLt,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (code D r n u).isLt]
  exact ⟨rfl,rfl⟩

theorem low_mean {U : Type} [Fintype U] {m h : ℕ} (e : U ≃ Fin (2^m)) (h0 : h ≤ m)
    (f : ℕ → ℝ) :
    mean (fun u => f ((e u).val % 2^h)) = mean (fun y => f (endCode h y).val) := by
  let v : Fin (2^(m-h)) × Bits h ≃ U :=
    ((Equiv.refl _).prodCongr (endCode h)).trans
      (finProdFinEquiv.trans ((finCongr (by rw [←pow_add,Nat.sub_add_cancel h0])).trans e.symm))
  have a (x : Fin (2^(m-h)) × Bits h) : (e (v x)).val % 2^h = (endCode h x.2).val := by
    simp only [v,Equiv.trans_apply,Equiv.apply_symm_apply]
    change ((endCode h x.2).val + 2^h*x.1.val) % 2^h = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (endCode h x.2).isLt]
  have b (g : U → ℝ) : mean g = mean (fun x => g (v x)) := by
    rw [mean,mean,v.sum_comp g,Fintype.card_congr v]
  rw [b,mean_product]
  simp only [a,mean_const]

def number (b P : ℕ) : Ω b P ≃ Fin (2^seedSize b P) :=
  ((Equiv.refl (Fin (2^P.log2))).prodCongr
    (((headCode (depth b P)).prodCongr (code (depth b P) (rowsize b P) (blocks b P))).trans
       finProdFinEquiv)).trans
    (finProdFinEquiv.trans (finCongr (by rw [←pow_add,←pow_add]; unfold seedSize;congr 1;omega)))

theorem digits {k h n : ℕ} (x : Fin (2^k)) (y : Fin (2^h)) (z : Fin (2^n)) :
    let a := z.val + 2^n*y.val + (2^h*2^n)*x.val
    a/2^n/2^h = x.val ∧ a/2^n%2^h = y.val ∧ a%2^n = z.val := by
  intro a
  have step : a = z.val + 2^n*(y.val+2^h*x.val) := by unfold a;ring
  rw [step,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt z.isLt,zero_add,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt y.isLt,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y.isLt,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.isLt]
  exact ⟨rfl,rfl,rfl⟩

theorem number_split (b P : ℕ) (x : Ω b P) :
    let h := depth b P
    let q := 2^(h+blocks b P*rowsize b P)
    let z := (number b P x).val
    z/q/2^h = x.1.val ∧ z/q%2^h = (headCode h x.2.1).val ∧
      z%q = (code h (rowsize b P) (blocks b P) x.2.2).val :=
  digits x.1 (headCode _ x.2.1) (code (depth b P) (rowsize b P) (blocks b P) x.2.2)

end
end PathWork
