import JobShop.Grid
import JobShop.Budget
import JobShop.AssignTags
import JobShop.Bool
namespace JS
open Route BoolSys Grid Asympt
open scoped Classical
noncomputable section
variable {V E : Type} {φ : E → Clause V}
variable {p B m g d Δ q R D k : ℕ} {η γ ε : ℝ}
def Restricted {T : Type} (rot : Bool) (X : System (Job m g) T D (m*g) g q m) (R : ℕ) : Prop :=
  (∀ j (u : Block D (m*g) g q R) b i, ∃ z : ℕ, dur X j u b i = 2^z) ∧
  (rot = false → ∀ j (u : Block D (m*g) g q R) b i, dur X j u b i ≠ 1 → i = j.1) ∧
  (rot = true → ∀ j l i a, ∃ e : Equiv.Perm (Block D (m*g) g q R × Bool),
    ∀ u, dur X j u.1 u.2 i = dur X l (e u).1 (e u).2 a)
def GoodGap {T : Type} (φ : E → Clause V) [Fintype E] (γ η : ℝ)
    (rot : Bool) (X : System (Job m g) T D (m*g) g q m) (R : ℕ) [NeZero g] : Prop :=
  let W := target D (m*g) g q R
  0 < W ∧ Restricted rot X R ∧ (unary X R : ℝ) ≤ (m+η)*W ∧
  ((∃ z, ∀ e, (φ e).holds z) → ∃ (s : Starts ℕ (Job m g) D (m*g) g q R m) (C : ℕ),
      Schedule X s C ∧ (C:ℝ) ≤ (1+2*η)*W) ∧
  (Gap φ γ → ∀ (s : Starts ℝ (Job m g) D (m*g) g q R m) (C : ℝ), 0 ≤ C →
      Schedule X s C → (1-3*η)*m*W ≤ C)

def lengthOK (Δ d m : ℕ) (η γ : ℝ) :=
  5 * ((27 * (8*deg Δ) : ℕ) : ℝ)^6 * Dense.failure ((η/m)^2/2) d < γ

theorem theta (hm : 0 < m) (hη : 0 < η) (h1 : η ≤ 1) :
    0 < (η / m)^2 ∧ (η/m)^2 ≤ 1 := by
  have h : η/m ≤ 1 := (div_le_one (by positivity : (0:ℝ) < m)).mpr
    (h1.trans (by exact_mod_cast hm))
  exact ⟨by positivity,pow_le_one₀ (by positivity) h⟩

theorem length_exists (Δ : ℕ) (hm : 0 < m) (hη : 0 < η) (h1 : η ≤ 1) (hg : 0 < γ) :
    ∃ d : ℕ, 0 < d ∧ lengthOK Δ d m η γ := by
  obtain ⟨a,b⟩ := theta hm hη h1
  exact Dense.choose_length (by positivity : 0 < (η/m)^2/2) (by linarith) hg
variable [Fintype V] [Fintype E] [NeZero g]

theorem gap_of_data (rot : Bool)
    (hm : 0 < m) (hη : 0 < η) (h1 : η ≤ 1) (hE : 0 < Fintype.card E)
    (hd : lengthOK Δ d m η γ)
    (hp : 0 < p) (baseB : B = ⌈2*(p:ℝ)/η⌉₊)
    (hg : ∃ t, g = 1 + t * m.factorial)
    (hpow : ∃ r : ℕ, R = 2^r) (hr : 4*(m:ℝ)*g ≤ η*R)
    (hk : 0 < k) (hq : q = R*k)
    (f : Allocation m g d φ) (whereAt : Position (Copy m) V E p)
    (code : Tags f → Code.OrderOf q)
    (bal : BalancedCopies f Δ) (hf : ConflictFree f hg)
    (hc : Colored f whereAt) (he : Earlier whereAt)
    (apart : ∀ x y, x ≠ y → Code.Apart k (code x) (code y)) :
    GoodGap φ γ η rot (shop (B:=B) f whereAt rot code) R := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨r,rfl⟩ := hpow
  have hR : 0 < 2^r := by positivity
  have hq0 : 0 < q := by rw [hq];positivity
  have g0 := NeZero.pos g
  obtain ⟨hb,hl⟩ := round_count_ceil hη h1 hp baseB
  have hB : 0 < B^p := by positivity
  have jobs : Fintype.card (Job m g) = m*g := by simp [Job,ZMod.card]
  let X := shop (B:=B) f whereAt rot code
  have block : Nonempty (Block (B^p) (m*g) g q (2^r)) :=
    ⟨((⟨0,hB⟩,⟨0,by positivity⟩,⟨0,g0⟩),⟨⟨0,hq0⟩,⟨0,by positivity⟩⟩)⟩
  haveI := block
  refine ⟨by unfold target;positivity,⟨fun j u b i => powTwo X j u rfl b i,?_,?_⟩,
    unary_bound X jobs hη h1 g0 hr hR hq0,?_,?_⟩
  · intro eq
    exact fixed_nonunit X (by simp [X,shop,variant,eq])
  · intro eq j l i a
    exact same_multiset X (by simp [X,shop,variant,eq]) j l i a _
  · rintro ⟨z,hz⟩
    obtain ⟨ρ,mo,sy⟩ := synchronize f hg whereAt hf hc he hz B
    refine ⟨_,_,scheduled f whereAt rot code ρ mo sy,yes_time hη h1 g0 hr hR ?_⟩
    push_cast
    exact hl
  · intro neg s C hn hs
    obtain ⟨hθ,hθ1⟩ := theta hm hη h1
    exact Route.no hs hn hB (by positivity) hη jobs.symm rfl hR (by rw [Nat.cast_mul,←mul_assoc];exact hr)
      hq apart (law f whereAt rot code hg hB)
      (fun z _ => edge_bound f whereAt hB z hm hθ hθ1 hE hd bal neg)
end
end JS
