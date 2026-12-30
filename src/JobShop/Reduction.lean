import JobShop.Gap
import JobShop.Size
import JobShop.GreedySetup
namespace JS
open BoolSys Grid Route Asympt Assign
open scoped Classical
noncomputable section

/-- Jobs and tags are finite. Only the ordered list of machine visits and unary
processing times is needed by the approximation algorithm. -/
structure Instance (m : ℕ) where
  g : ℕ
  nz : NeZero g
  D : ℕ
  q : ℕ
  R : ℕ
  T : Type
  finite : Fintype T
  instanceData : System (Job m g) T D (m*g) g q m

attribute [instance] Instance.nz Instance.finite

namespace Instance
variable {m : ℕ} (I : Instance m)
def scale := target I.D (m*I.g) I.g I.q I.R
def cost (M : ℕ) := Size.pool M I.scale I.D I.q (Fintype.card I.T)
def valid (rot : Bool) := Restricted rot I.instanceData I.R
def feasible (v : ℝ) := 0 ≤ v ∧ ∃ s : Starts ℝ (Job m I.g) I.D (m*I.g) I.g I.q I.R m,
  Schedule I.instanceData s v
def attained (v : ℕ) := ∃ s : Starts ℕ (Job m I.g) I.D (m*I.g) I.g I.q I.R m,
  Schedule I.instanceData s v
end Instance

def Approx (m : ℕ) (rot : Bool) (ε : ℝ) (alg : Instance m → ℝ) : Prop :=
  ∀ I, I.valid rot → I.feasible (alg I) ∧
    ∀ C : ℕ, I.attained C → alg I ≤ (m-ε)*C

def suitable (m : ℕ) (η ε : ℝ) := 0 < η ∧ η < 1/20 ∧ 6*m*η < ε

theorem choose_eta {m : ℕ} (hm : 0 < m) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℚ, suitable m η ε := by
  obtain ⟨a,h,h'⟩ := exists_rat_btwn (show (0:ℝ) < min (1/20) (ε/(6*m)) by positivity)
  obtain ⟨b,c⟩ := lt_min_iff.mp h'
  exact ⟨a,h,b,by rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0:ℝ)<6*m)).mp c⟩

variable {V E : Type} {φ : E → Clause V} [Fintype V] [Fintype E]
variable {m d Δ g : ℕ} {η γ ε : ℝ} {rot : Bool}

def scaleR (m : ℕ) (η : ℝ) : ℝ := 4*m/η
def limit (m d Δ : ℕ) (η : ℝ) := max 2 (cutoff m d Δ (scaleR m η))
def timeCoeff (m d Δ : ℕ) (η : ℝ) (r : ℕ) :=
  Size.coeff m (digitsBound (deg Δ) m d) (tagBase m (queryFactor (deg Δ) m d))
    η (4*scaleR m η) (2*scaleR m η) r

def GapWithSize (φ : E → Clause V) (rot : Bool) (d Δ : ℕ) (γ η : ℝ) (I : Instance m) :=
  let M := Fintype.card E
  I.g = gridSize m d M ∧ GoodGap φ γ η rot I.instanceData I.R ∧
  ∀ r : ℕ, (I.cost M : ℝ)^r ≤
      (2:ℝ)^(timeCoeff m d Δ η r * ((M:ℝ)/I.g * Real.logb 2 M))

def construct (φ : E → Clause V) (m d Δ : ℕ) (η : ℝ) (rot : Bool) : Instance m :=
  let M := Fintype.card E
  let g := gridSize m d M
  letI : NeZero g := ⟨(grid_pos _ _ _).ne'⟩
  let p := positionsCount Δ m d M g
  let B := ⌈2*(p:ℝ)/η⌉₊
  let R := nextPower ⌈scaleR m η*g⌉₊
  let u := Greedy.build φ Δ d (scaleR m η) (grid_congr m d M)
  ⟨g,inferInstance,B^p,R*depth M g,R,Tags u.f,inferInstance,shop u.f u.pos rot u.code⟩

set_option maxHeartbeats 1600000 in
theorem reduction (rot : Bool) (hm : 0 < m) (hη : 0 < η) (h1 : η ≤ 1)
    (hd : 0 < d) (hlen : lengthOK Δ d m η γ)
    (ho : OccBound φ Δ) (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (large : limit m d Δ η ≤ Fintype.card E) :
    GapWithSize φ rot d Δ γ η (construct φ m d Δ η rot) := by
  let M := Fintype.card E
  have hM : 2 ≤ M := (le_max_left _ _).trans large
  have hE : 0 < M := by omega
  let g := gridSize m d M
  have h0 : 0 < g := grid_pos _ _ _
  haveI : NeZero g := ⟨h0.ne'⟩
  have hg : ∃ t, g = 1 + t * m.factorial := grid_congr _ _ _
  let A := scaleR m η
  have hA : 1 ≤ A := by
    have v : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    exact (le_div_iff₀ hη).mpr (by linarith)
  let R := nextPower ⌈A*g⌉₊
  let k := depth M g
  let p := positionsCount Δ m d M g
  let B := ⌈2*(p:ℝ)/η⌉₊
  have hp0 : 0 < p := positionsCount_pos
  have hpow : g^(12*d) ≤ M := grid_power _ _ hE
  have hk : 0 < k := lt_of_lt_of_le (by positivity : 0 < g^2) (depth_lower hd h0 hpow)
  have hr : 4*(m:ℝ)*g ≤ η*R := by
    have a := mul_le_mul_of_nonneg_left (power_lower (A*g)) hη.le
    apply le_trans _ a
    unfold A scaleR
    exact le_of_eq (by field_simp)
  let u := Greedy.build φ Δ d A hg
  let f := u.f
  let pos := u.pos
  let code := u.code
  obtain ⟨hp,_,bal,hf,hc,he,hQ,hcode⟩ :=
    Greedy.setup hd hE ho cover hA ((le_max_right _ _).trans large) rfl hg
  refine ⟨rfl,?_,?_⟩
  · exact gap_of_data rot hm hη h1 hE hlen hp0 rfl hg
      (R:=R) ⟨_,rfl⟩ hr hk rfl f pos code bal hf hc he hcode
  · intro r
    exact Size.actual (Query f) m r hM hd hpow hη hA hp rfl rfl rfl rfl hQ

theorem strict_gap (he : suitable m η ε) :
    (m-ε)*(1+2*η) < (1-3*η)*m := by
  obtain ⟨a,_,b⟩ := he
  have p : 0 < ε := lt_of_le_of_lt (by positivity) b
  nlinarith [show 0 ≤ (m:ℝ)*η by positivity]

theorem distinguish {I : Instance m} {alg : Instance m → ℝ}
    (ha : Approx m rot ε alg) (he : ε < (m:ℝ)-1) (hs : suitable m η ε)
    (h : GoodGap φ γ η rot I.instanceData I.R)
    (yn : (∃ z, ∀ e, (φ e).holds z) ∨ Gap φ γ) :
    alg I < (1-3*η)*m*I.scale ↔ ∃ z, ∀ e, (φ e).holds z := by
  obtain ⟨hT,ok,_,yesCase,noCase⟩ := h
  obtain ⟨⟨nn,s,feas⟩,approx⟩ := ha I ok
  constructor
  · intro low
    exact yn.resolve_right fun neg => (not_lt_of_ge (noCase neg s _ nn feas)) low
  · intro sat
    obtain ⟨u,C,hc,b⟩ := yesCase sat
    apply lt_of_le_of_lt (approx C ⟨u,hc⟩)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ (m:ℝ)-ε))
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (strict_gap hs) (by exact_mod_cast hT)
end
end JS
