import JointDivision
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j k m : ℕ} {w : Word} {c : Config} {s : ℝ}
    {e : Law (Clock T)} {W : Weight T} (a : Sample (Fin (2^D)) T)

variable {p : Clock T → Law (Trace Word T)}
def value (e : Law (Clock T)) (p : Clock T → Law (Trace Word T)) (W : Weight T)
    (s : ℝ) : Eval T := fun f => weigh e p W (fun _ r => count f r)/s
theorem vzero : value e p W s (fun _ => 0) = 0 := by
  simp [value,weigh,count]
def Covers (p : Clock T → Law (Trace Word T)) (s : ℝ) (d : ℕ) (w : Word) :=
  ∀ f : Word → ℝ, (∀ i, 0 ≤ f i) → ∀ t, (p t).E (count (fun i => f i.x)) ≤ s*(uniform d w).E f
theorem val_stable (hw : GoodWeight W) (e : Law (Clock T)) (hp : Covers p s d w) :
    Stable d w (value e p W s) := by
  intro f g hf hg same
  have bound (l h : TestTick T) (hl : unitTest l) (hh : unitTest h)
      (eq : ∀ i (z : Tick Word T), z.x = (uniform d w).read i → l z = h z) :
      weigh e p W (fun _ r => count l r) ≤ weigh e p W (fun _ r => count h r) := by
    let outside (x : Word) : ℝ := if x ∈ univ.image (uniform d w).read then 0 else 1
    have zero : (uniform d w).E outside = 0 := by
      apply sum_eq_zero
      intro i _
      simp [outside,mem_image_of_mem _ (mem_univ i)]
    apply Law.mono
    intro i
    let t := e.read i
    have null := hp outside (by intro; unfold outside;split <;> norm_num) t
    rw [zero,mul_zero] at null
    rw [← sub_nonpos,←Law.minus]
    apply le_trans _ null
    apply Law.mono
    intro u
    let r := (p t).read u
    have diff := Occupancy.sum_compare r.book l (fun z => h z + outside z.x) (by
      intro z _
      dsimp only [outside]
      split
      · next c =>
        obtain ⟨j,_,m⟩ := mem_image.mp c
        rw [eq j z m.symm,add_zero]
      linarith [(hl z).2,(hh z).1])
    have delta : count l r - count h r ≤ count (fun i => outside i.x) r := by
      apply sub_le_iff_le_add'.mpr
      unfold count
      apply diff.trans
      exact le_of_eq (by induction r.book with
        | nil => simp
        | cons i l ih => simp only [List.map_cons,List.sum_cons,ih];ring)
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left delta (hw.1 _ _)).trans
      (mul_le_of_le_one_left (count_nn _ (by intro;unfold outside;split <;> norm_num)) (hw.2 _ _))
  unfold value
  rw [le_antisymm (bound f g hf hg same) (bound g f hg hf (fun i z hz => (same i z hz).symm))]

end
end FlowShop.CurrentPaths.Joint.Survival
