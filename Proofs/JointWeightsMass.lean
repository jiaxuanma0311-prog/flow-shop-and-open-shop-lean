import JointWeights
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints
open scoped Classical
noncomputable section
variable {T : ℕ}

open Finset

variable {X Y : Type}

theorem atomic (p : Law Y) (g : Y → X) (w : Y → ℝ) (A : Finset X)
    (cover : ∀ j, g (p.read j) ∈ A) (f : X → ℝ) :
    p.E (fun y => w y * f (g y)) =
      ∑ a ∈ A, p.E (fun y => w y * (if g y = a then 1 else 0)) * f a := by
  unfold Law.E
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,ite_mul,cover i,mul_assoc]

/-- Finite disintegration on the union of the images. Neither observation
type needs to be finite and a zero fibre receives weight zero. -/
theorem reweight (p : Law X) (q : Law Y) (g : Y → X) (w : Y → ℝ)
    (nn : ∀ y, 0 ≤ w y)
    (dom : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
       q.E (fun y => w y * f (g y)) ≤ p.E f) :
    ∃ u : X → ℝ, (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ 1) ∧
      ∀ f : X → ℝ, q.E (fun y => w y * f (g y)) = p.E (fun x => u x * f x) := by
  let a := fun x => q.E (fun y => w y * (if g y = x then 1 else 0))
  let b := fun x => p.E (fun y => if y = x then 1 else 0)
  have lower (x) : 0 ≤ a x := by
    unfold a
    rw [← q.constE 0]
    exact q.mono (fun _ => mul_nonneg (nn _) (by split <;> norm_num))
  have upper (x) : a x ≤ b x := dom (fun y => if y = x then 1 else 0)
    (fun _ => by dsimp;split <;> norm_num)
  let u := fun x => a x / b x
  have eq (x) : a x = u x * b x := by
    by_cases h : b x = 0
    · dsimp only [u];rw [h,mul_zero];linarith [lower x, upper x]
    exact (div_mul_cancel₀ _ h).symm
  refine ⟨u,fun x => div_nonneg (lower x) ((lower x).trans (upper x)),?_,?_⟩
  · intro x
    rcases ((lower x).trans (upper x)).eq_or_lt with h|h
    · simp [u,←h]
    exact (div_le_iff₀ h).mpr (by rw [one_mul];exact upper x)
  intro f
  let A := (univ.image p.read) ∪ (univ.image (g ∘ q.read))
  have cp (i) : id (p.read i) ∈ A :=
    mem_union.mpr (.inl (mem_image_of_mem p.read (mem_univ i)))
  have cq (i) : g (q.read i) ∈ A :=
    mem_union.mpr (.inr (mem_image_of_mem (g ∘ q.read) (mem_univ i)))
  rw [atomic q g w A cq f]
  have ep := atomic p id (fun _ => 1) A cp (fun x => u x * f x)
  simp only [id_eq,one_mul] at ep
  rw [ep]
  apply sum_congr rfl
  intro x _
  change a x * f x = b x * (u x * f x)
  rw [eq]
  ring

theorem project (e : Law X) (toClock : X → Clock T) (target : Law (Clock T))
    (same : ∀ f, e.E (fun x => f (toClock x)) = target.E f)
    (q : Clock T → Law (Trace Word T)) (D : X → Trace Word T → ℝ)
    (dn : ∀ x y, 0 ≤ D x y) (du : ∀ x y, D x y ≤ 1) :
    ∃ V : Weight T, GoodWeight V ∧ ∀ f : Weight T,
      e.E (fun x => (q (toClock x)).E (fun y => D x y * f (toClock x) y)) =
        weigh target q V f := by
  let A := target.bind (fun t => (q t).map (fun y => (t,y)))
  let B := e.bind (fun x => (q (toClock x)).map (fun y => (x,y)))
  let g := fun z : X × Trace Word T => (toClock z.1,z.2)
  let w := fun z : X × Trace Word T => D z.1 z.2
  have dom (f : Clock T × Trace Word T → ℝ) (nn : ∀ z, 0 ≤ f z) :
      B.E (fun z => w z * f (g z)) ≤ A.E f := by
    apply le_trans (b:= B.E (fun z => f (g z)))
    · exact B.mono (fun i => mul_le_of_le_one_left (nn _) (du _ _))
    · simp only [A,B,Law.bindE,Law.mapE,g]
      exact (same (fun t => (q t).E (fun y => f (t,y)))).le
  obtain ⟨u,hn,hu,h⟩ := reweight A B g w (fun _ => dn _ _) dom
  refine ⟨fun t y => u (t,y),⟨fun _ _ => hn _,fun _ _ => hu _⟩,?_⟩
  intro f
  simpa only [A,B,Law.bindE,Law.mapE,g,w,weigh] using h (fun z => f z.1 z.2)
end
end FlowShop.CurrentPaths.Joint.Survival
