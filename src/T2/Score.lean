import T2.PathParameters
namespace FinalT2.Bill
open FinalT2.Path Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {A I : Type} [Fintype A] [Fintype I] [Nonempty A]
    {d n : ℕ} (f : I → A → Bool)
def charge (d : ℕ) (i : I) (a : A) := 2*d + (f i a).toNat
def divisor (d : ℕ) (i : I) := ∑ a, charge f d i a
def multiplier (d n : ℕ) := ∏ i, (divisor f d i)^n

omit [Fintype I] in
theorem div_pos (hd : 0 < d) (i : I) : 0 < divisor f d i :=
  sum_pos (fun a _ => by unfold charge; positivity) univ_nonempty

theorem mult_pos (hd : 0 < d) (n : ℕ) : 0 < multiplier f d n :=
  prod_pos fun i _ => pow_pos (div_pos f hd i) _

variable [DecidableEq I]

def total (d : ℕ) (r : Fin n → A) :=
  ∑ i, (∏ k, charge f d i (r k)*Fintype.card A) *
    ∏ j ∈ univ.erase i, (divisor f d j)^n

theorem total_eq (hd : 0 < d) (r : Fin n → A) :
    (total f d r : ℚ) = potential d f r * multiplier f d n := by
  rw [total,potential,Nat.cast_sum,sum_mul]
  refine sum_congr rfl ?_
  intro i _
  have den : ∑ z, numerator d f i z = (divisor f d i : ℚ) := by
    simp [numerator,divisor,charge]
  rw [multiplier,←mul_prod_erase _ _ (mem_univ i)]
  simp only [weight,den,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  rw [←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast (div_pos f hd i).ne'))]
  simp [charge,numerator]

theorem le_iff (hd : 0 < d) (r s : Fin n → A) :
    total f d r ≤ total f d s ↔ potential d f r ≤ potential d f s := by
  have pos : 0 < (multiplier f d n:ℚ) := by exact_mod_cast mult_pos f hd n
  rw [←Nat.cast_le (α:=ℚ),total_eq f hd,total_eq f hd]
  exact ⟨fun h => le_of_mul_le_mul_right h pos, fun h => mul_le_mul_of_nonneg_right h pos.le⟩

def extend (r : Fin n → A) (x : A) := Fin.cons (α:=fun _ : Fin (n+1) => A) x r
def best (d : ℕ) (r : Fin n → A) (z : A) (l : List A) : A :=
  l.foldl (fun b x => if total f d (extend r x) ≤ total f d (extend r b) then x else b) z

theorem best_eq (hd : 0 < d) (r : Fin n → A) (z : A) (l : List A) :
    best f d r z l = least (fun x => potential d f (extend r x)) z l := by
  induction l generalizing z with
  | nil => rfl
  | cons x l ih =>
    unfold best at *
    rw [List.foldl_cons,least,ih]
    simp only [le_iff f hd]

def generate (d : ℕ) (z : A) (l : List A) : (n : ℕ) → Fin n → A
  | 0 => Fin.elim0
  | k+1 =>
    let prev := generate d z l k
    extend prev (best f d prev z l)

theorem generate_eq (hd : 0 < d) (z : A) (l : List A) (n : ℕ) :
    generate f d z l n = fill d f z l n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [generate,ih,fill]
    simp only [best_eq f hd,extend]

#print axioms generate_eq
end FinalT2.Bill
