import JointContraction
namespace FlowShop.CurrentPaths.Joint.Endpoints
open Finset Trace
noncomputable section
variable {T : ℕ} {X Z : Type} [Fintype Z] [DecidableEq Z]

abbrev Bin (T : ℕ) := Clock T → Clock T
def Coarsens (h q : Bin T) := ∃ g : Bin T, h = g ∘ q
def law (e : Law (Clock T)) (h : Clock T → Z) (i : Z) := e.E (ind h i)
omit [Fintype Z] in
theorem law_nn (e : Law (Clock T)) (h : Clock T → Z) (i : Z) : 0 ≤ law e h i := by
  unfold law
  rw [← e.constE 0]
  apply Law.mono
  intro j
  simp only [ind]; split <;> norm_num

theorem law_total (e : Law (Clock T)) (h : Clock T → Z) : ∑ z, law e h z = 1 := by
  simp only [law,Law.interchange]
  simp [ind]

def dist (h : Bin T) (e r : Law (Clock T)) := distance (law e h) (law r h)
theorem dist_nn (h : Bin T) (e r : Law (Clock T)) : 0 ≤ dist h e r :=
  sum_nonneg (s:=univ) fun i _ => χ_nn (law_nn e h i) (law_nn r h i)

theorem dist_le (h : Bin T) (e r : Law (Clock T)) : dist h e r ≤ 2 := by
  have point (i : Clock T) : χ (law e h i) (law r h i) ≤ law e h i + law r h i := by
    have x := law_nn e h i
    have y := law_nn r h i
    unfold χ
    rcases (add_nonneg x y).eq_or_lt with z|z
    · rw [← z,div_zero]
    · apply (div_le_iff₀ z).mpr
      nlinarith [mul_nonneg x y]
  have m := sum_le_sum (s:=univ) (fun i _ => point i)
  rw [sum_add_distrib,law_total,law_total] at m
  exact m.trans_eq (by norm_num)

theorem dist_mono {h q : Bin T} (coarse : Coarsens h q) (e r : Law (Clock T)) :
    dist h e r ≤ dist q e r := by
  obtain ⟨g,rfl⟩ := coarse
  have compute (a : Law (Clock T)) (z : Clock T) :
      law a (g ∘ q) z = ∑ i ∈ univ.filter (fun i => g i = z), law a q i := by
    unfold law
    rw [Law.interchange]
    simp [ind]
    rfl
  have point (z) : χ (law e (g ∘ q) z) (law r (g ∘ q) z) ≤
      ∑ i ∈ univ.filter (fun i => g i = z), χ (law e q i) (law r q i) := by
    rw [compute,compute]
    exact χ_group _ _ _ (fun _ _ => law_nn _ _ _) (fun _ _ => law_nn _ _ _)
  unfold dist distance
  apply (sum_le_sum (s:=univ) (fun i _ => point i)).trans
  simp only [sum_filter]
  rw [sum_comm]
  simp

def finish (e : Law (Clock T)) (p : Clock T → Law (Trace X T)) :=
  e.bind (fun t => (p t).map Trace.out)
theorem end_eq (e : Law (Clock T)) (p : Clock T → Law (Trace X T)) (h : Bin T) :
    law (finish e p) h = endLaw e p h := by
  funext z
  rw [law,finish,Law.bindE]; rfl

def right (c : Config) (small : c.β ≤ 1/4)
    (e : Law (Clock T)) (p : Clock T → Law (Trace X T)) :=
  Law.fork (2*c.β) (by linarith [c.lo]) (by linarith) e e (finish e p)
theorem right_E (c : Config) (small : c.β ≤ 1/4)
    (e : Law (Clock T)) (p : Clock T → Law (Trace X T)) (f : Clock T → ℝ) :
    (right c small e p).E f = e.E (rightIn c p f) := by
  rw [right,Law.forkE,finish,Law.bindE]
  unfold rightIn
  rw [Law.plus,Law.scale,Law.scale]
  simp only [Law.mapE]
  unfold after
  ring

theorem fork_bound (c : Config) (small : c.β ≤ 1/4)
    (e : Law (Clock T)) (p q : Clock T → Law (Trace X T))
    (h : Bin T) (flag : Bool) :
    let e' := right c small e p
    let r := finish e (fun t => correct c flag t (branch c t (p t) q))
    (dist h e (finish e p) + dist h e' (finish e' q))/2 ≤
      (1-c.β/4)*dist h e r + 3*dist h (finish e p) (finish e' q) + 6*c.η := by
  intro e' r
  have a : law e' h = fun i => e.E (rightIn c p (ind h i)) :=
    funext fun _ => right_E _ _ _ _ _
  have b : law (finish e' q) h = rhs e p q h c := by
    rw [end_eq]
    exact funext fun _ => right_E _ _ _ _ _
  unfold dist
  rw [a,b,end_eq]
  unfold r
  rw [end_eq]
  exact contraction e p q h c flag
end
end FlowShop.CurrentPaths.Joint.Endpoints

