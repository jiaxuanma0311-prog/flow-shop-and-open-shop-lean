import SeedExistBook

namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Seed.Existence Kernel ScanLaw
open scoped Classical
noncomputable section
namespace Meter
variable {A C U V R : Type} {T : ℕ}

def guarded (on : Mode → Bool) (x : Cell A C U T) : Cell A (Mode × C) U T :=
  ⟨lift on x.gate,fun c => on c.1 && x.active c.2,x.budget,x.output⟩

def branch (coin : A → Mode) (xs ys : Book A C U T) : Book A (Mode × C) U T :=
  ⟨selectGate coin,fun _ => false,0,fun _ => []⟩ ::
    (xs.map (guarded Prod.fst) ++ ys.map (guarded Prod.snd))

theorem branch_tape (coin : A → Mode) (xs ys : Book A C U T) :
    (branch coin xs ys).map Cell.gate = cat coin (xs.map Cell.gate) (ys.map Cell.gate) := by
  simp only [branch,List.map_cons,List.map_append,List.map_map,cat]
  rfl

variable [Fintype A] [Nonempty A]

theorem suffix (on : Mode → Bool) (xs : Book A C U T) (ys : Book A (Mode × C) U T)
    (m : Mode) (z : ℝ) (hz : ∀ c, budget ys (m,c) = z) (c : C) :
    budget (xs.map (guarded on) ++ ys) (m,c) = (if on m then budget xs c else 0) + z := by
  induction xs generalizing c with
  | nil => simp [budget,hz]
  | cons x xs ih =>
    cases eq : on m <;>
      simp [budget,guarded,lift,ih,eq,mean_add_const,mean_const,add_assoc]

theorem conserve {cfg : Config} {coin : A → Mode} (coins : Coins cfg coin)
    (xs ys : Book A C U T) {l s : ℝ} (ratio : (1+2*cfg.β)*l = s)
    (a : ∀ c, budget xs c = l) (b : ∀ c, budget ys c = s) (c : Mode × C) :
    budget (branch coin xs ys) c = s := by
  have right (m : Mode) (x : C) : budget (ys.map (guarded Prod.snd)) (m,x) =
      if m.2 then s else 0 := by
    simpa [b] using suffix Prod.snd ys [] m 0 (fun _ => rfl) x
  have both (m : Mode) (x : C) :
      budget (xs.map (guarded Prod.fst) ++ ys.map (guarded Prod.snd)) (m,x) =
        (if m.1 then l else 0) + (if m.2 then s else 0) := by
    rw [suffix _ _ _ m _ (right m),a]
  simp only [branch,budget,selectGate,both,Bool.false_eq_true,↓reduceIte,zero_add]
  have h := coins (fun m => (if m.1 then l else 0) + (if m.2 then s else 0))
  simp only [Bool.false_eq_true,↓reduceIte,zero_add,add_zero] at h
  linarith

def blank : Cell A C U T := ⟨idle,fun _ => false,0,fun _ => []⟩
def terminal (g : Source U T) (s : ℝ) (out : U → List ℕ) (d : ℕ) : Book A C U T :=
  ⟨g.gate,fun _ => true,s,out⟩ :: List.replicate (width d-1) blank

theorem terminal_mass (g : Source U T) (s : ℝ) (out : U → List ℕ) (d : ℕ) (x : C) :
    budget (terminal (A:=A) g s out d) x = s := by
  have idle_cost (n : ℕ) : budget (List.replicate n (blank (A:=A) (U:=U) (T:=T))) x = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,budget]
      simp only [blank,idle,Bool.false_eq_true,↓reduceIte,zero_add] at ih ⊢
      rw [ih,mean_const]
  rw [terminal,budget]
  simp only [Source.gate,if_true,idle_cost,mean_const,add_zero]

#print axioms conserve

end Meter
end
end FlowShop.CurrentPaths.Joint.Preorder
