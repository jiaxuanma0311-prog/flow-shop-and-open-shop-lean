import ForcedWait
namespace SharpFlow
open FlowShop.Compose Finset
open scoped Classical
noncomputable section
namespace Window
variable {m n P J T C : ℕ} {s : Grid} {a : Window J T} {r : Routes m n P}
variable {Ω : Type} [Fintype Ω]
/-- Slots are numbered starting at 1 and positions at 0. -/
def Reads {L : ℕ} (path : Fin L → ℕ) (table : Finset (ℕ × ℕ)) :=
  ∃ t : Fin L → ℕ, StrictMono t ∧ ∀ h, (path h,t h) ∈ table

/-- The table guarantee needed from Lemma 3, with c_p = p/d. -/
def PathBound {L : ℕ} (path : Ω → Fin L → ℕ) (p d J P : ℕ) :=
  ∀ table : Finset (ℕ × ℕ), (∀ z ∈ table, z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ L*P) →
    7*Fintype.card Ω ≤ 8*(univ.filter (fun w => Reads (path w) table)).card →
    p*J*L ≤ d*table.card

def Pass {L : ℕ} (a : Window J T) (r : Routes m n P)
    (path : Fin L → ℕ) (width : ℕ) :=
  ∃ (j : ℕ) (f : Fin L → ℕ), ∀ h, f h ∈ a.events ∧
    r.owner (f h) = j ∧ a.pos (f h) = path h ∧ a.width (f h) = width

theorem reads_of_pass (u : OnSchedule a r s C) {L w : ℕ} {path : Fin L → ℕ}
    (inc : StrictMono path) (pass : a.Pass r path w) :
    Reads path (a.table w) := by
  obtain ⟨j,f,h⟩ := pass
  refine ⟨fun z => a.endpoint (f z)/a.width (f z),?_,?_⟩
  · intro x y xy
    obtain ⟨mx,jx,px,wx⟩ := h x
    obtain ⟨my,jy,py,wy⟩ := h y
    exact u.increasing mx my (jx.trans jy.symm) (by rw [px,py]; exact inc xy)
      (wx.trans wy.symm)
  · intro x
    obtain ⟨mx,_,px,wx⟩ := h x
    rw [← px,← wx]
    exact a.recorded mx

def lengthAt (P e : ℕ) := 4^(P-e)
def stepAt (m n D e : ℕ) := D*((n*m+1)*4^e)

theorem volume_id {e : ℕ} (he : e < P) (m n D : ℕ) :
    lengthAt P e * stepAt m n D e = D * volume m n P := by
  unfold lengthAt stepAt volume
  conv => rhs; rw [← Nat.sub_add_cancel he.le, pow_add]
  ring

theorem step_inj (m n : ℕ) {D : ℕ} (hd : 0 < D) :
    Function.Injective (stepAt m n D) := by
  intro e f eq
  apply work_injective m n
  exact congrArg Nat.succ (Nat.eq_of_mul_eq_mul_left hd eq)

/-- In ticks T = 2D Γ, so 2d T = p Jwin (D V).
    All structural inputs concern the original scheduled visits and
    path family. In particular no capacity estimate is an input. -/
theorem lemma5 (u : OnSchedule a r s C) (path : ∀ e, Ω → Fin (lengthAt P e) → ℕ)
    (A : Finset ℕ) {p d W : ℕ} (hj : 0 < J) (hp : 0 < p) (ratio : p ≤ d)
    (budget : W ≤ P) (scale : 2*d*T ≤ p*W*(u.D*volume m n P))
    (levels : ∀ e ∈ A, e < P)
    (bound : ∀ e ∈ A, PathBound (path e) p d J P)
    (inc : ∀ e ∈ A, ∀ w, StrictMono (path e w))
    (pass : ∀ e ∈ A, 7*Fintype.card Ω ≤ 8*(univ.filter (fun w =>
      a.Pass r (path e w) (stepAt m n u.D e))).card) :
    3*A.card ≤ 2*W ∧ A.card ≤ W := by
  let V := u.D * volume m n P
  let width := stepAt m n u.D
  have vd : 0 < V := Nat.mul_pos u.posD (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  have demand : ∀ w ∈ A.image width, p*J*V ≤ d*(a.table w).card*w := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    have len : lengthAt P e * width e = V := volume_id (levels e he) m n u.D
    have widthPos : 0 < width e := Nat.pos_of_ne_zero (fun eq => by
      rw [eq,mul_zero] at len; omega)
    have fit : T ≤ lengthAt P e*P*width e := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*d)
      calc
        _ ≤ p*W*V := scale
        _ ≤ 2*d*P*V := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) budget)
        _ = _ := by rw [← len]; ring
    have shape (z) (hz : z ∈ a.table (width e)) :
        z.1 < J ∧ 0 < z.2 ∧ z.2 ≤ lengthAt P e*P := by
      obtain ⟨a1,a2,a3⟩ := table_shape hz
      exact ⟨a1,a2,a3.trans (by
        simpa only [Nat.mul_div_cancel _ widthPos] using (show T/width e ≤ lengthAt P e*P*width e/width e from
          Nat.div_le_div_right fit))⟩
    have sub : univ.filter (fun w => a.Pass r (path e w) (width e)) ⊆
        univ.filter (fun w => Reads (path e w) (a.table (width e))) := by
      intro w hz
      exact mem_filter.mpr ⟨mem_univ _,reads_of_pass u (inc e he w) (mem_filter.mp hz).2⟩
    have c := bound e he _ shape ((pass e he).trans (Nat.mul_le_mul_left _ (card_le_card sub)))
    rw [← len, ← mul_assoc]
    exact Nat.mul_le_mul_right _ c
  have paid := a.capacity (A.image width) demand
  rw [card_image_of_injective _ (step_inj m n u.posD)] at paid
  have cost : 3*A.card ≤ 2*W := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hp hj) vd)
    calc
      _ = A.card*(3*(p*J*V)) := by ring
      _ ≤ d*(J*(4*T)) := paid
      _ = 2*J*(2*d*T) := by ring
      _ ≤ 2*J*(p*W*V) := Nat.mul_le_mul_left _ scale
      _ = _ := by ring
  exact ⟨cost,by omega⟩
end Window
end
end SharpFlow
