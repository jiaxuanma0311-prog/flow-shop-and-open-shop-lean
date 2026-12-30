import JointWeights
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

abbrev TestTick (T : ℕ) := Tick Word T → ℝ
def unitTest (f : TestTick T) := ∀ i, 0 ≤ f i ∧ f i ≤ 1
def atom (z : Fin (2^D)) (f : TestTick T) :=
  ((2^D:ℕ):ℝ)/a.S * a.poll.E (count (fun i => if a.label i.x = z then f i else 0))
def part (d : ℕ) (w : Word) (f : TestTick T) :=
  (uniform d w).E (fun x => atom a (a.label x) f)
theorem split_part (d : ℕ) (w : Word) (f : TestTick T) :
    part a (d+1) w f = (part a d (w++[false]) f + part a d (w++[true]) f)/2 := by
  rw [part,uniform,fairE];rfl

theorem all_part (lab : a.label = index D) (f : TestTick T) :
    a.S * part a D [] f = a.poll.E (count f) := by
  have h := grid_uniform D (fun i => a.poll.E (count
     (fun z => if a.label z.x = i then f z else 0)))
  rw [Law.interchange] at h
  simp [Trace.interchange] at h
  simp only [part,atom,Law.scale,Nat.cast_pow,Nat.cast_ofNat,lab] at h ⊢
  rw [←mul_assoc,mul_div_cancel₀ _ a.sp.ne']
  exact h

abbrev Eval (T : ℕ) := TestTick T → ℝ
def FitsAt (d : ℕ) (w : Word) (M : Eval T) :=
  ∀ f : TestTick T, unitTest f → part a d w f = M f
def Stable (d : ℕ) (w : Word) (M : Eval T) :=
  ∀ f g : TestTick T, unitTest f → unitTest g →
    (∀ i z, z.x = (uniform d w).read i → f z = g z) → M f = M g
theorem part_stable (d : ℕ) (w : Word) (f g : TestTick T)
    (con : ∀ i z, a.label z.x = a.label ((uniform d w).read i) → f z = g z) :
    part a d w f = part a d w g := by
  unfold part Law.E
  apply sum_congr rfl
  intro i _
  have eq : (fun z => if a.label z.x = a.label ((uniform d w).read i) then f z else 0) =
      (fun z => if a.label z.x = a.label ((uniform d w).read i) then g z else 0) := by
    funext z
    split
    · exact con i z (by assumption)
    rfl
  dsimp only [atom]
  rw [eq]

end
end FlowShop.CurrentPaths.Joint.Survival
