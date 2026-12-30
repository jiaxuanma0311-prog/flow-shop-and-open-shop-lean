import JointSim
namespace FlowShop.CurrentPaths.Joint
open Finset Kernel Seed
noncomputable section

def draw (A : Type) [Fintype A] [Nonempty A] : Law A where
  Ω := A
  fin := inferInstance
  w _ := 1 / Fintype.card A
  nn _ := by positivity
  one := by
    have hn : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
    simp [hn.ne']
  read := id

theorem drawE {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (draw A).E f = mean f := by
  simp only [Law.E,draw,id_eq,mean,← mul_sum]
  ring

namespace ScanLaw
variable {A C U V R : Type} {T : ℕ}
variable (b : Block A C U (T+2)) (port : U → V → U) (table : R → ℕ → A × V)
def run (u : U) (i : R) : ℕ → C → Clock T → Clock T
  | 0, _, t => t
  | n+1, x, t => run u i n (b.control n x (table i n).1)
      (b.clock n x (table i n).1 (port u (table i n).2) t)

theorem increasing (u : U) (i : R) (n : ℕ) (x : C) : Monotone (run b port table u i n x) := by
  induction n generalizing x with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih _ (b.mono _ _ _ _ h)
theorem advancing (ad : ∀ n x a u t, t ≤ b.clock n x a u t)
    (u : U) (i : R) (n : ℕ) (x : C) (t : Clock T) : t ≤ run b port table u i n x t := by
  induction n generalizing x t with
  | zero => exact le_rfl
  | succ n ih => rw [run]; exact (ad _ _ _ _ _).trans (ih _ _)
def target (cut : Clock T) : Block A C U (T+2) := {b with deadline := cut}
theorem on_row (cut : Clock T) (u : U) (i : R) (n : ℕ) (x : C) (t : Clock T) :
    onRow (exactProgram (instantiate (target b cut) (port u))) (table i) n (x,t)
      = bit cut.val (run b port table u i n x t) := by
  induction n generalizing x t with
  | zero =>
    change (if decide (t < cut) then (1:ℝ) else 0) = bit cut.val t
    simp only [decide_eq_true_eq,bit,Fin.lt_def]
  | succ n ih => rw [onRow,run]; exact ih _ _
variable [Fintype U] [Fintype R] [Nonempty U] [Nonempty R]
def generated (W : ℕ) (x : C) : K T := fun t =>
  (draw U).bind (fun u => (draw R).map (fun i => run b port table u i W x t))

theorem ordered (ad : ∀ n x a u t, t ≤ b.clock n x a u t) (W : ℕ) (x : C) :
    MonotoneClock (generated b port table W x) := by
  constructor
  · intro n t s h
    simp only [generated,Law.bindE,Law.mapE]
    exact Law.mono _ (fun _ => Law.mono _ (fun _ => earlier n (increasing b port table _ _ _ _ h)))
  · rintro t ⟨u,i⟩
    exact advancing b port table ad u i _ _ t

theorem exact_value (cut : Clock T) (W : ℕ) (x : C) (t : Clock T) :
    (generated b port table W x t).E (bit cut.val) =
      actual (target b cut) port table W x t := by
  simp only [generated,Law.bindE,Law.mapE,drawE,actual,on_row]

variable [Fintype V] [Nonempty V] [Fintype A] [Nonempty A] [Fintype C]
theorem join {c : Config} {l s : ℝ} {X : Type} {step : X → Clock T → Clock T}
    {L : Tree c X l} {D : Tree c X s} {p q : K T}
    (h : (1+2*c.β)*l = s) (left : Implements step L p) (right : Implements step D q)
    (ad : ∀ n x a u t, t ≤ b.clock n x a u t) (W : ℕ) (x : C)
    {error δ ε : ℝ} {J B width : ℕ} (mix : mixes port error)
    (jp : 0 < J) (grid : ((J:ℝ)+1)*error + 1/J ≤ ε)
    (bp : 0 < B) (size : Fintype.card C * (B+1) ≤ width)
    (advice : good table W width δ) (limit : (W:ℝ)*ε + W*(1/(B:ℝ)) + δ ≤ c.η)
    (scan : ∀ cut t, t < cut → value (target b cut) id W x t =
      (Kernel.split c p q t).E (bit cut.val)) :
    Implements step (.node h true L D) (generated b port table W x) := by
  apply Implements.block h left right (ordered b port table ad W x)
  intro t n ht
  by_cases e : n < T+2
  · let cut : Clock T := ⟨n,e⟩
    have z := block_test (target b cut) port table (net port jp mix grid) bp size advice x t
    rw [scan cut t ht,← exact_value] at z
    exact z.trans (add_le_add le_rfl limit)
  · have k : bit (T:=T) n = fun _ => 1 := by
      funext i
      exact if_pos (by have := i.isLt; omega)
    rw [k,Law.constE,Law.constE]
    exact le_add_of_nonneg_right c.nn
end ScanLaw
end
end FlowShop.CurrentPaths.Joint

