import JobShop.SH
import JobShop.Charge

namespace JS
open BoolSys Route Asympt
open scoped Classical
noncomputable section
variable {m d : ℕ} {η ε : ℝ} {rot : Bool} {P : PCP}

/-- The cost parameter contains the source size, the actual unary volume,
the five enumeration sizes, and finite scan counts. -/
def workload (P : PCP) (m d : ℕ) (rot : Bool) (η : ℝ) (x : CNF) :=
  let y := P.out x
  x.N + if hn : ∀ e, 0 < (y.row e).width then
    let φ := Raw.clean y.row hn
    let M := Fintype.card (Raw.Kept y.row)
    if limit m d P.Δ η ≤ M then
      let I := construct φ m d P.Δ η rot
      I.cost M + scans φ m d P.Δ η + unary I.instanceData I.R
    else Fintype.card (Raw.Active y.row → F)
  else 0

def overhead (P : PCP) (m d : ℕ) (η : ℝ) :=
  2 + scanFactor m d P.Δ + (m+1) + 2^(3*limit m d P.Δ η)

theorem absorb {N w a c : ℕ} (hn : 4 ≤ N) (hw : 1 ≤ w)
    (h : a ≤ c * (N*w)^6) : a ≤ (N*w)^(c+6) := by
  have v := Nat.lt_pow_self (a:=N*w) (n:=c) (by nlinarith : 1 < N*w)
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul_right _ v.le)

set_option maxHeartbeats 900000 in
theorem workload_bound (x : CNF) (rot : Bool) (hn : 4 ≤ x.N)
    (hm : 0 < m) (hd : 0 < d) (hη : 0 < η) (h1 : η ≤ 1)
    (hlen : lengthOK P.Δ d m η P.γ) :
    workload P m d rot η x ≤ (x.N*(plan P m d rot η x).weight)^(overhead P m d η+6) := by
  have hw : 1 ≤ (plan P m d rot η x).weight := by
    generalize plan P m d rot η x = s
    cases s with
    | direct => exact le_rfl
    | call M I => exact (Size.covers _ _ _ _ _).1
  apply absorb hn hw
  let Z := (x.N*(plan P m d rot η x).weight)^6
  have w : 1 ≤ x.N*(plan P m d rot η x).weight := by nlinarith
  have z : x.N ≤ Z := (Nat.le_mul_of_pos_right _ hw).trans (Nat.le_self_pow (by decide) _)
  have z1 : 1 ≤ Z := by omega
  change _ ≤ overhead P m d η * Z
  unfold workload
  dsimp only
  by_cases ne : ∀ e, 0 < ((P.out x).row e).width
  · rw [dif_pos ne]
    let φ := Raw.clean (P.out x).row ne
    let M := Fintype.card (Raw.Kept (P.out x).row)
    by_cases big : limit m d P.Δ η ≤ M
    · rw [if_pos big]
      let I := construct φ m d P.Δ η rot
      have eq : (plan P m d rot η x).weight = I.cost M := by
        unfold plan;rw [dif_pos ne];try dsimp only
        rw [if_pos big];rfl
      have a : I.cost M ≤ x.N*(plan P m d rot η x).weight := by rw [eq];nlinarith
      have b : I.cost M ≤ Z := a.trans (Nat.le_self_pow (by decide) _)
      have hl := actual_scans rot hm hd hη h1 (Raw.cover ne) big
      have c : scans φ m d P.Δ η ≤ scanFactor m d P.Δ * Z :=
        hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 6))
      have prop := reduction (φ:=φ) rot hm hη h1 hd hlen
        (Raw.preserves_occ ne (P.degree x)) (Raw.cover ne) big
      have hvol : (unary I.instanceData I.R : ℝ) ≤ (m+η)*I.scale := prop.2.1.2.2.1
      have ht : I.scale ≤ I.cost M := (Size.covers _ _ _ _ _).2.2.1
      have out : unary I.instanceData I.R ≤ (m+1)*Z := by
        have hh : (unary I.instanceData I.R:ℝ) ≤ ((m:ℝ)+1)*Z :=
          hvol.trans (mul_le_mul (by linarith) (Nat.cast_le.mpr (ht.trans b)) (by positivity) (by positivity))
        exact_mod_cast hh
      change x.N + (I.cost M + scans φ m d P.Δ η + unary I.instanceData I.R) ≤ _
      unfold overhead
      rw [add_mul,add_mul,add_mul]
      omega
    · rw [if_neg big]
      have small := search_size ne (le_of_not_ge big)
      have a := small.trans (Nat.le_mul_of_pos_right _ z1)
      unfold overhead
      rw [add_mul,add_mul,add_mul]
      omega
  · rw [dif_neg ne]
    unfold overhead
    rw [add_mul,add_mul,add_mul]
    omega

/-- A polynomial number of elementary evaluation steps per unit of the
measured work can be absorbed in the same power saving. -/
theorem time_bound (x : CNF) (rot : Bool) (hn : 4 ≤ x.N)
    (hm : 0 < m) (hd : 0 < d) (hη : 0 < η) (h1 : η ≤ 1)
    (hlen : lengthOK P.Δ d m η P.γ) (r : ℕ) :
    (workload P m d rot η x : ℝ)^r ≤
      (2:ℝ)^(coefficient P m d η ((overhead P m d η+6)*r) * (x.N:ℝ)^(1-tau d)) := by
  apply le_trans _ (combined (prepare P rot hm hd hη h1 hlen x) hd hn _)
  have h := Nat.pow_le_pow_left (workload_bound x rot hn hm hd hη h1 hlen) r
  rw [←pow_mul,mul_pow] at h
  unfold polynomialBudget
  exact_mod_cast h

/-- Residual implementation obligation. A fixed polynomial in the accounted work
is sufficient. At very small sizes allow a constant bound as well. -/
def Evaluation (P : PCP) (Det : Deterministic) (m : ℕ) (rot : Bool)
    (alg : Instance m → ℝ) : Prop :=
  ∀ a : ℚ, 0 < (a:ℝ) → (a:ℝ) < 1/20 → ∀ d : ℕ, 0 < d →
    lengthOK P.Δ d m a P.γ → ∃ r : ℕ, Det (fun x => (plan P m d rot a x).run a alg)
      (fun x => ((max 2 (workload P m d rot a x) : ℕ):ℝ)^r)

theorem thm03_conditional (P : PCP) (Det : Deterministic) (sh : SizeSH Det)
    (hm : 2 ≤ m) (hε : 0 < ε) (he : ε < (m:ℝ)-1)
    (rot : Bool) (alg : Instance m → ℝ)
    (exec : Evaluation P Det m rot alg) :
    ¬ Approx m rot ε alg := by
  intro approx
  have mp : 0 < m := by omega
  obtain ⟨a,hs⟩ := choose_eta mp hε
  have ha := hs.1
  have ha' := hs.2.1
  have h1 : (a:ℝ) ≤ 1 := by linarith
  obtain ⟨d,hd,hlen⟩ := length_exists P.Δ mp ha h1 P.pos
  obtain ⟨r,run⟩ := exec a ha ha' d hd hlen
  exact sh _ _ run (fun x => (prepare P rot mp hd ha h1 hlen x).correct approx he hs)
    (tau d) (tau_pos hd) _ (coefficient_pos P m hd a ((overhead P m d a+6)*r))
    (fun x hn => by
      have hw : 2 ≤ workload P m d rot a x :=
        (show 2 ≤ x.N by omega).trans (Nat.le_add_right _ _)
      rw [max_eq_right hw]
      exact time_bound x rot hn mp hd ha h1 hlen r)
end
end JS
