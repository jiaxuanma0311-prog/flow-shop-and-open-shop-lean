import JointProfiles
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T d j m : ℕ} {w : Word} {a : Sample (Fin (2^D)) T}
    {e : Law (Clock T)} {W : Weight T}


variable {p : Clock T → Law (Trace Word T)}

theorem weigh_mono (hw : GoodWeight W) (e : Law (Clock T)) {f g : Weight T}
    (le : ∀ t i, f t ((p t).read i) ≤ g t ((p t).read i)) :
    weigh e p W f ≤ weigh e p W g :=
  e.mono (fun _ => Law.mono _ (fun _ => mul_le_mul_of_nonneg_left (le _ _) (hw.1 _ _)))

theorem weigh_eq (e : Law (Clock T)) (W : Weight T) {f g : Weight T}
    (h : ∀ t i, f t ((p t).read i) = g t ((p t).read i)) :
    weigh e p W f = weigh e p W g := by
  unfold weigh
  apply congrArg e.E
  funext t
  unfold Law.E
  apply sum_congr rfl
  intro i _
  simp only [h]

theorem weigh_nn (hw : GoodWeight W) (e : Law (Clock T)) (p : Clock T → Law (Trace Word T))
    {f : Weight T} (nn : ∀ t r, 0 ≤ f t r) : 0 ≤ weigh e p W f := by
  rw [← e.constE 0]
  apply e.mono
  intro i
  rw [← (p (e.read i)).constE 0]
  exact Law.mono _ (fun _ => mul_nonneg (hw.1 _ _) (nn _ _))

theorem walk_valid (a : Sample (Fin (2^D)) T) (d j : ℕ) (w : Word) (m : ℕ)
    (t : Clock T) : ValidLaw a.step t (walk a d j w m t) :=
  Tree.valid a.step a.adv _ t

theorem count_size (r : Trace Word T) : r.count (fun _ => 1) = r.size := by
  simp [count,size]

theorem Inside.mass (h : Inside a d j w m e W) :
    Forest.cap a.cfg j * (1 - missing a d w) =
    e.E (fun t => (walk a d j w m t).E (fun r => W t r * r.size)) := by
  rw [missing,sub_sub_cancel,h _ (fun _ => ⟨zero_le_one,le_rfl⟩),value,
    mul_div_cancel₀ _ (positive a.cfg j).ne']
  simp only [weigh,count_size]

theorem Inside.mass_le (h : Inside a d j w m e W) (hw : GoodWeight W)
    {f : TestTick T} (hf : unitTest f) : part a d w f ≤ 1 := by
  rw [h _ hf,value,div_le_iff₀ (positive a.cfg j),one_mul]
  apply le_trans (b:=e.E (fun _ => Forest.cap a.cfg j))
  · apply Law.mono
    intro i
    let t := e.read i
    have gross : (walk a d j w m t).E Trace.gross = Forest.cap a.cfg j :=
      (Tree.stats a.step (grow a.cfg a.block d j w m) t).first
    change (walk a d j w m t).E _ ≤ Forest.cap a.cfg j
    rw [← gross]
    apply Law.mono
    intro u
    let r := (walk a d j w m t).read u
    have le : r.count f ≤ r.size := by
      rw [←count_size]
      exact Occupancy.sum_compare _ _ _ (fun z _ => (hf z).2)
    exact (mul_le_of_le_one_left (count_nn _ (fun i => (hf i).1))
      (hw.2 t r)).trans (le.trans (walk_valid _ _ _ _ _ t u).bounded)
  exact (e.constE _).le

theorem Inside.mass_nn (h : Inside a d j w m e W) (hw : GoodWeight W)
    {f : TestTick T} (hf : unitTest f) : 0 ≤ part a d w f := by
  rw [h _ hf,value]
  exact div_nonneg (weigh_nn hw _ _ (fun _ r => count_nn r (fun i => (hf i).1)))
    (positive _ _).le

theorem Inside.missing_nn (h : Inside a d j w m e W) (hw : GoodWeight W) :
    0 ≤ missing a d w :=
  sub_nonneg.mpr (h.mass_le hw (f:=fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩))

theorem Inside.weight_loss (h : Inside a d j w m e W) (hw : GoodWeight W)
    {q : ℝ} (hq : 0 < q) :
    1 - e.E (fun t => (walk a d j w m t).E (W t)) ≤ q * missing a d w + 1/q :=
  weighted a.step (grow a.cfg a.block d j w m) e W a.adv hw.1 hw.2 hq h.mass.le

theorem Inside.weight_loss_weigh (h : Inside a d j w m e W) (hw : GoodWeight W)
    {q : ℝ} (hq : 0 < q) :
    1 - weigh e (walk a d j w m) W (fun _ _ => 1) ≤ q * missing a d w + 1/q := by
  simpa only [weigh,mul_one] using h.weight_loss hw hq

end
end FlowShop.CurrentPaths.Joint.Survival
