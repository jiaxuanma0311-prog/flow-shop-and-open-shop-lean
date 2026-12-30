import T2.SlotsWindow

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Reference Joint.Family Joint.Kernel SharpFlow.Window

def parameters (P : ℕ) (hp : 2 ≤ P) : Parameters :=
  have p : (1:ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have h (t : ℝ) (nt : t ≤ 0) : (P:ℝ)^t ≤ 1 := by
    simpa using (rpow_le_rpow_of_exponent_le p nt)
  ⟨(P:ℝ)^(-99/100:ℝ), by positivity, h _ (by norm_num),
    (P:ℝ)^(-120:ℝ), by positivity, h _ (by norm_num)⟩

def Compare (hp : 2 ≤ P) (port : PortMap) (s : ℕ)
    (B : Finset (ℕ × ℕ)) (k : Key P) :=
  ∀ n, n+1 ≤ s/2 → ∀ x : Position P, ∀ v : Node,
    choose (depth P) k.val (initialJ s) 0 x.val = some v →
      Dominates (clock (read (T:=s*P) B P (parameters P hp) v.depth 0 v n))
        (genClock B P hp port (blocks P) v (s/2))

def Retain (hp : 2 ≤ P) (s : ℕ) (B : Finset (ℕ × ℕ)) (k : Key P) :=
  (∑' n, geomAtom (1/S s) n * loss (reader P s B (parameters P hp) k) n) ≤ S s/80

def FineEstimate (hp : 2 ≤ P) (s : ℕ) (B : Finset (ℕ × ℕ)) (k : Key P) (A : ℝ) :=
  let c := parameters P hp
  ∀ U : Finset (Pair P s), event _ _ B ⊆ U → U ⊆ rectangle _ _ →
    U.card = ⌈((2^depth P:ℕ):ℝ)*S s⌉₊ →
    Reveal.kl (prob P s B c k) (uniformOn U) ≤
      A + 4*(1/256)*(fineCount P s B c k / massAt P s B c k)

def CoarseEstimate (hp : 2 ≤ P) (s : ℕ) (B : Finset (ℕ × ℕ)) (k : Key P) (C : ℝ) :=
  let c := parameters P hp
  coarseCount P s B c k / (2*massAt P s B c k) ≤ C

def AnalysisAt (hp : 2 ≤ P) (port : PortMap) (a : Fin (P+1)) (A C : ℝ) :=
  let s := 4^a.val
  ∀ B : Finset (ℕ × ℕ), (∀ z ∈ B, z.1 < 2^depth P ∧ 0 < z.2 ∧ z.2 ≤ s*P) →
    (B.card:ℝ) < ((2^depth P:ℕ):ℝ)*S s →
    ∀ k : Good B (path P hp port a) (splitSeed P),
      Compare hp port s B k.val ∧ Retain hp s B k.val ∧
      (1/50 ≤ massAt P s B (parameters P hp) k.val →
       massAt P s B (parameters P hp) k.val ≤ 1 →
       FineEstimate hp s B k.val A ∧ CoarseEstimate hp s B k.val C)

theorem path_bound (big : 2^200 ≤ P) (hp : 2 ≤ P) (port : PortMap)
    (a : Fin (P+1)) (ha : 1 ≤ a.val)
    {A C : ℝ} (analysis : AnalysisAt hp port a A C) :
    PathBound (path P hp port a) 1 (divisor A C) (2^depth P) P := by
  intro B table pass
  rw [one_mul]
  let s := 4^a.val
  have hs : 4 ≤ s := (by decide : 4 ≤ 4^1).trans (Nat.pow_le_pow_right (by decide) ha)
  have even : 2 ∣ s := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ (by omega))
  by_cases lar : ((2^depth P:ℕ):ℝ)*S s ≤ B.card
  · exact automatic hs A C B lar
  have small := lt_of_not_ge lar
  let K : Set (Key P) := {k | 3/4 ≤ score B (path P hp port a) (splitSeed P) k}
  let c := parameters P hp
  have many : (P:ℝ)/4 ≤ Fintype.card K := (good_keys hp port a B pass).2
  have facts (k : K) : 0 < massAt P s B c k.val ∧
      FineEstimate hp s B k.val A ∧ CoarseEstimate hp s B k.val C := by
    obtain ⟨cmp,loss,est⟩ := analysis B table small k
    obtain ⟨_,lo,hi⟩ := conditional_mass hp port a ha B (fun z h => (table z h).2) k c
      (fun n h => root_compare P hp port a B k.val c n (cmp n h)) loss
    exact ⟨lt_of_lt_of_le (by norm_num) lo,est lo hi⟩
  exact slot_bound big hp hs even B (fun z h => (table z h).1) small K many c
    (fun k => (facts k).1) (fun U i m t k => (facts k).2.1 U i m t) (fun k => (facts k).2.2)

theorem export_bound (big : 2^200 ≤ P) (hp : 2 ≤ P)
    (H : SharpFlow.Tests.Ports.Numbered.Provider) {A C : ℝ}
    (analysis : ∀ a : Fin (P+1), 1 ≤ a.val → AnalysisAt hp (Export.port H) a A C) :
    ∀ e, e < P →
      PathBound ((Export.family H P hp).path e) 1 (divisor A C) (Export.family H P hp).size P := by
  intro e he
  have ha : 1 ≤ (Export.level P e).val := by change 1 ≤ P-e; omega
  exact path_bound big hp (Export.port H) (Export.level P e) ha (analysis _ ha)

#print axioms path_bound
#print axioms export_bound

end
end FinalT2.Path.Slots

