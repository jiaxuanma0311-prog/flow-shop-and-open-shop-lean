import JointPayment
namespace FlowShop.CurrentPaths.Joint.Cross
open Trace Forest Endpoints Orders Finset
noncomputable section
variable {T : ℕ} {c : Config} {d j a : ℕ} {w : Word} {b : ℕ → Bool}
    {step : Word → Clock T → Clock T} {s L : ℝ}
def Detect (V : Clock T → ℝ) (h : Bin T) (q : ℝ) :=
  ∀ i t, i ≤ t → h i ≠ h t → q ≤ V t - V i
def probe (g : Test T) (h : Bin T) (r : Run T) :=
  r.count (fun e => g e.x (h e.b))
theorem probe_range (g : Test T) (gn : ∀ x t, 0 ≤ g x t) (gu : ∀ x t, g x t ≤ 1)
    (h : Bin T) (r : Run T) : 0 ≤ probe g h r ∧ probe g h r ≤ r.size := by
  refine ⟨count_nn _ (fun _ => gn _ _),?_⟩
  have le := Occupancy.sum_compare r.book (fun e => g e.x (h e.b)) (fun _ => (1:ℝ))
    (fun _ _ => gu _ _)
  simpa only [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one] using le

theorem tested (adv : ∀ x t, t ≤ step x t) {V : Clock T → ℝ} (mono : Monotone V) {h : Bin T}
    (hit : Detect V h (s*L)) (sp : 0 < s) (lp : 0 < L)
    (g : Test T) (gn : ∀ x t, 0 ≤ g x t) (gu : ∀ x t, g x t ≤ 1)
    {t : Clock T} {r : Run T} (ok : Valid step t r) :
    probe g h r ≤ r.count (fun i => g i.x (h t)) + pay V t r + r.gross^2/(s*L) := by
  have nn : 0 ≤ r.count (fun i => g i.x (h t)) := count_nn _ (fun _ => gn _ _)
  have pn := pay_pos V step mono t ok
  by_cases fixed : ∀ e ∈ r.book, h t = h e.b
  · have e : probe g h r ≤ r.count (fun i => g i.x (h t)) :=
      Occupancy.sum_compare _ _ _ (fun u hu => by rw [fixed u hu])
    exact (e.trans (le_add_of_nonneg_right pn)).trans (le_add_of_nonneg_right (by positivity))
  push_neg at fixed
  obtain ⟨z,hz,ne⟩ := fixed
  have de := hit _ _ (le_trans (ok.tick z hz).1 (by rw [(ok.tick z hz).2.1]; exact adv _ _)) ne
  have b := mono (ok.tick z hz).2.2
  have lower : s*L ≤ r.lost + (V r.out - V t) := by
    unfold lost
    linarith [ok.bounded]
  have sys := (probe_range g gn gu h r).2.trans ok.bounded
  have frac : 0 ≤ r.gross^2/(s*L) := by positivity
  unfold pay
  rcases le_total r.gross (r.lost + (V r.out-V t)) with v|v
  · rw [min_eq_left v];linarith
  rw [min_eq_right v]
  have hh : r.gross ≤ r.gross^2/(s*L) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (lower.trans v) (by linarith [(probe_range g gn gu h r).1])
  linarith [mul_pos sp lp]

end
end FlowShop.CurrentPaths.Joint.Cross
