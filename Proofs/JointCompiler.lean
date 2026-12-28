import JointTape
import SeedExistBudget
import JointMix
namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Kernel ScanLaw Seed Seed.Existence
noncomputable section
variable {A U X : Type} {T : ℕ}

abbrev Alphabet (m : ℕ) := Fin m ⊕ Fin (m-1) ⊕ Unit
def pick (m : ℕ) : Alphabet m → Mode :=
  Sum.elim (fun _ => (true,false)) (Sum.elim (fun _ => (false,true)) (fun _ => (true,true)))

theorem exact_coins (m : ℕ) (cfg : Config) (pos : 0 < m) (h : cfg.β = 1 / (2*m)) :
    Coins cfg (pick m) := by
  intro f
  simp only [mean,Alphabet,pick,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_sub pos,Nat.cast_one,h]
  have pm : 0 < (m:ℝ) := by positivity
  rw [show (m:ℝ)+(m-1+1)=2*m by ring]
  field_simp
  ring

def Stack : ℕ → Type
  | 0 => Unit
  | d+1 => Mode × Stack d
instance stackSize (d : ℕ) : Fintype (Stack d) := by
  induction d with
  | zero => rw [Stack]; infer_instance
  | succ i ih => rw [Stack]; letI := ih; infer_instance

theorem card (d : ℕ) : Fintype.card (Stack d) = 4^d := by
  induction d with
  | zero => rw [Fintype.card_congr (Equiv.cast (show Stack 0 = Unit by rfl))]; simp
  | succ i ih =>
    rw [Fintype.card_congr (Equiv.cast (show Stack (i+1) = (Mode × Stack i) by rfl)),Fintype.card_prod,ih,pow_succ']
    simp [Mode]

def width (d : ℕ) := 2^(d+1)-1
theorem width_step (d : ℕ) : width (d+1) = width d + width d + 1 := by
  unfold width
  have h : 0 < 2^(d+1) := by positivity
  rw [pow_succ _ (d+1)]
  omega

variable [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
theorem idle_test {C : Type} (n : ℕ) (c : C) (f : Clock T → ℝ) (t : Clock T) :
    test f (List.replicate n (idle (A:=A) (U:=U))) c t = f t := by
  induction n with
  | zero => simp [test]
  | succ n ih => simp [List.replicate_succ,test,idle,mean_const]; exact ih

structure Source (U : Type) (T : ℕ) where
  use : U → Clock T → Clock T
  mono : ∀ i, Monotone (use i)
  adv : ∀ i t, t ≤ use i t

def Source.law (g : Source U T) : K T := fun t => (draw U).map (fun u => g.use u t)
def Source.gate {C : Type} (g : Source U T) : Gate A C U T :=
  ⟨fun x _ => x,fun _ _ => g.use,fun _ _ => g.mono,fun _ _ => g.adv⟩

/-- A terminal or boundary call gets one seed. All remaining symbols
in its reserved subtree are ignored. -/
theorem call_test (g : Source U T) (d : ℕ) :
    ∃ xs : Tape A (Stack d) U T, xs.length = width d ∧ Computes xs g.law := by
  refine ⟨g.gate :: List.replicate (width d - 1) idle,?_,?_⟩
  · have h : 2 ≤ 2^(d+1) := Nat.le_self_pow (by omega) _
    simp only [List.length_cons,List.length_replicate,width]
    omega
  · intro f c t
    simp only [test,idle_test,Source.gate,mean_const,Source.law,Law.mapE,drawE]

inductive Fragment (cfg : Config) (U : Type) [Fintype U] [Nonempty U] :
    ℕ → K T → Prop
  | call (d : ℕ) (g : Source U T) : Fragment cfg U d g.law
  | fork {d : ℕ} {p q : K T} :
      Fragment cfg U d p → Fragment cfg U d q →
        Fragment cfg U (d+1) (Kernel.split cfg p q)

theorem compiler {cfg : Config} {p : K T} {d : ℕ} {coin : A → Mode}
    (coins : Coins cfg coin) (prog : Fragment cfg U d p) :
    ∃ xs : Tape A (Stack d) U T, xs.length = width d ∧ Computes xs p := by
  induction prog with
  | call d g => exact call_test _ _
  | @fork n p q _ _ ih jh =>
    obtain ⟨xs,lx,hx⟩ := ih
    obtain ⟨ys,ly,hy⟩ := jh
    refine ⟨cat coin xs ys,?_,cat_test coins hx hy⟩
    simp only [cat,List.length_cons,List.length_append,List.length_map,lx,ly,width_step]

omit [Nonempty A] [Nonempty U] in
theorem compiled_value (xs : Tape A (Stack d) U T) {k : K T}
    (h : Computes xs k) (n : Clock T) (c : Stack d) :
    ∀ cut t, t < cut → value (target (asBlock xs n) cut) id xs.length c t =
      (k t).E (bit cut.val) := by
  intro cut t _
  exact (compiled xs cut c t).trans (h _ _ _)
end
end FlowShop.CurrentPaths.Joint.Preorder

