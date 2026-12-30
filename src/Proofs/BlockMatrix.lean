import BlockLemma
import Coefficient

/-! Instantiate the paths of Lemma 1 directly from a rectangular
    matrix. The dyadic common multiple D clears every class denominator,
    so R = DAB suffices for all jobs and all machine groups. -/
namespace FlowShop.Multiscale
open Finset FlowShop.Compression
noncomputable section

variable {s : Shop} {i j z : ℕ}

def idx (s : Shop) (j i : ℕ) :=
  if hi : i < (keys s j).card then (keys s j).orderEmbOfFin rfl ⟨i,hi⟩ else 0

theorem idx_mem (hi : i < (keys s j).card) : idx s j i ∈ keys s j := by
  rw [idx,dif_pos hi]
  exact orderEmbOfFin_mem _ _ _

theorem idx_order {l : ℕ} (hi : i < (keys s j).card)
    (hl : l < (keys s j).card) : idx s j i < idx s j l ↔ i < l := by
  simp only [idx,dif_pos hi,dif_pos hl,OrderEmbedding.lt_iff_lt]
  rfl

theorem sum_idx {M : Type} [AddCommMonoid M] (s : Shop) (j : ℕ) (f : ℕ → M) :
    ∑ i : Fin (keys s j).card, f (idx s j i.val) = ∑ z ∈ keys s j, f z := by
  rw [sum_subtype (keys s j) (fun _ => Iff.rfl)]
  apply Fintype.sum_equiv ((keys s j).orderIsoOfFin rfl).toEquiv
  intro i
  rw [idx,dif_pos i.isLt]
  rfl

def power (s : Shop) (j z : ℕ) :=
  if h : z ∈ keys s j then roundExp s (s.p ((support s j z).min' (runs h)) j) else 0

theorem power_eq (s : Shop) (j z : ℕ) : 2^power s j z = nom s j z := by
  unfold power nom
  split <;> simp

def units (s : Shop) := max 1 (D s * (A s*B s))

def scaled (s : Shop) (x j z : ℕ) :=
  if x ∈ support s j z then s.p x j * s.m * (D s / nom s j z) else 0

def build (s : Shop) : Paths (Fin s.n) (Fin s.m) where
  n j := (keys s j.val).card
  e j i := power s j.val (idx s j.val i)
  w x j i := scaled s x.val j.val (idx s j.val i)
  H := exponent (5*K s) 1
  R := units s
  pos := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)

theorem fraction (hj : j < s.n) (hz : z ∈ keys s j) (x : ℕ) :
    (scaled s x j z:ℚ) / units s = coeff s j z x := by
  let o := part hj hz
  have a := o.posA
  have eqn : nom s j z = o.nominal := nominal_eq o
  have n : 0 < nom s j z := eqn.symm ▸ o.posN
  have hd : nom s j z ∣ D s := eqn.symm ▸ o.divides
  have d : 0 < D s := by unfold D; positivity
  have pos := Nat.mul_pos d a
  rw [units,max_eq_right (show 1 ≤ D s * (A s*B s) from pos),scaled,coeff]
  split
  · have eq : (↑(D s / nom s j z) : ℚ) * nom s j z = D s := by
      exact_mod_cast Nat.div_mul_cancel hd
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    have u := (bounds s).2.2.1
    have b := o.posB
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    calc
      _ = ((s.p x j:ℚ)*s.m) *
          ((↑(D s / nom s j z) : ℚ) * nom s j z * ((A s:ℚ)*B s)) := by ring
      _ = _ := by rw [eq]
  · simp

theorem build_load (j : Fin s.n) :
    duration ((build s).e j) ((build s).n j) ≤ 2^(build s).H := by
  change (∑ i ∈ range (keys s j.val).card, 2^power s j.val (idx s j.val i)) ≤ D s
  simp_rw [power_eq]
  rw [← Fin.sum_univ_eq_sum_range, sum_idx s j.val (nom s j.val)]
  exact path_bound j.isLt

theorem coeff_eq (j : Fin s.n) (x : Fin s.m) (i : ℕ) (hi : i < (build s).n j) :
    (build s).c j x i = coeff s j.val (idx s j.val i) x.val :=
  fraction j.isLt (idx_mem hi) x.val

theorem build_sep (j : Fin s.n) : Separated ((build s).c j) ((build s).n j) := by
  intro x i hi l hl a b
  rw [coeff_eq j x i hi] at a
  rw [coeff_eq j x l hl] at b
  have eq := disjoint a b
  have u := idx_order (s:=s) (j:=j.val) (i:=i) (l:=l) hi hl
  have v := idx_order (s:=s) (j:=j.val) (i:=l) (l:=i) hl hi
  omega

theorem build_norm (j : Fin s.n) (i : ℕ) (hi : i < (build s).n j) :
    ∑ x, (build s).c j x i ^ 2 ≤ 1 := by
  simp_rw [fun x => coeff_eq j x i hi]
  rw [Fin.sum_univ_eq_sum_range (fun x => (coeff s j.val (idx s j.val i) x)^2)]
  exact norm_sq j.isLt (idx_mem hi)

theorem job_weight (x : Fin s.m) (j : Fin s.n) :
    (∑ i : Fin ((build s).n j),
      (2:ℚ)^((build s).e j i.val) * (build s).c j x i.val) =
      ∑ z ∈ keys s j.val, (nom s j.val z:ℚ) * coeff s j.val z x.val := by
  rw [← sum_idx s j.val (fun z => (nom s j.val z:ℚ) * coeff s j.val z x.val)]
  apply sum_congr rfl
  intro i _
  rw [coeff_eq j x i.val i.isLt,← power_eq,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem build_cap (x : Fin s.m) :
    ∑ o : (build s).Op, 2^((build s).expn o) * (build s).w x o.1 o.2.val ≤
      2^(build s).H*(build s).R := by
  let p := build s
  have h : ∑ o : p.Op, (2:ℚ)^(p.expn o) * p.c o.1 x o.2.val ≤ (D s:ℚ) := by
    rw [Fintype.sum_sigma]
    simp only [Paths.expn]
    have target := machine_D x.isLt
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => ∑ z ∈ keys s j, (nom s j z:ℚ) * coeff s j z x.val) s.n] at target
    exact le_trans (le_of_eq (sum_congr rfl fun j _ => job_weight x j)) target
  have hr : 0 < (p.R:ℚ) := Nat.cast_pos.mpr p.pos
  unfold Paths.c at h
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul] at h
  rw [← div_eq_mul_inv,div_le_iff₀ hr] at h
  change (∑ o : p.Op, 2^(p.expn o) * p.w x o.1 o.2.val) ≤ D s*p.R
  exact_mod_cast h

theorem valid (s : Shop) : (build s).Valid :=
  ⟨build_load,build_sep,build_norm,build_cap⟩

theorem compressed_batches (s : Shop) (li : Signing) :
    ∃ t, (build s).Certificate t :=
  (build s).lemma_one (valid s) li

end
end FlowShop.Multiscale
