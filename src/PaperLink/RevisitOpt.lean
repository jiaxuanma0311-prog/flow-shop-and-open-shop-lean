import PaperLink.Revisit
import JobShop.Reduction

namespace PaperLink.JobShop
open JS.Route

section System
variable {J T : Type} {q D A g R m : ℕ} (X : System J T D A g q m)

/-- Integer start times can be read as real start times on the same route. -/
theorem cast_schedule {s : Starts ℕ J D A g q R m} {C : ℕ} (h : Schedule X s C) :
    Schedule X (fun j u b i => (s j u b i : ℝ)) (C : ℝ) := by
  have lift {x y p : ℕ} (hxy : x + p ≤ y) : (x : ℝ) + p ≤ y := by
    rw [← Nat.cast_add, Nat.cast_le]
    exact hxy
  refine ⟨fun _ _ _ _ => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro j u b i
    exact lift (h.done j u b i)
  · intro j u v b d i l hlt
    exact lift (h.chain j u v b d i l hlt)
  · intro j k u v b d i ne
    exact (h.disjoint j k u v b d i ne).imp lift lift

variable [Fintype J]

/-- In a nonempty job and block pair, the primary operation in the second
lap has positive duration only if the repetition base is positive. With
no such pair the only deadline constraint is nonnegativity. -/
theorem schedule_iff_positive (s : Starts ℝ J D A g q R m) (C : ℝ)
    (hp : ∀ j (u : Block D A g q R) b i, 0 < dur X j u b i) :
    (0 ≤ C ∧ Schedule X s C) ↔
    ShopModel.Feasible (routed X R).time (routed X R).before
      (routed X R).conflict (flatten s) C := by
  by_cases hr : 0 < R
  · exact ⟨fun h => (schedule_iff X s C hr h.1).mp h.2,
      fun h => ⟨h.nonneg, (schedule_iff X s C hr h.nonneg).mpr h⟩⟩
  have no (j : J) (u : Block D A g q R) : False := by
    have h := hp j u true (mach X j u)
    have hq : q + 1 - u.2.1.val ≠ 0 := by have := u.2.1.isLt; omega
    rw [dur, if_pos ⟨rfl, rfl⟩, JS.Overlap.len] at h
    have hz := congrArg (fun t : ℕ => t ^ (q + 1 - u.2.1.val)) (Nat.eq_zero_of_not_pos hr)
    exact h.ne' (hz.trans (zero_pow hq))
  constructor
  · intro h
    exact ⟨h.1, fun x => (no x.1 x.2.1).elim, fun x => (no x.1 x.2.1).elim,
      fun x => (no x.1 x.2.1).elim⟩
  · intro h
    exact ⟨h.nonneg, fun j u => (no j u).elim, fun j u => (no j u).elim,
      fun j u => (no j u).elim, fun j _ u => (no j u).elim⟩

end System

variable {m : ℕ} {rot : Bool} (I : JS.Instance m)

/-- Each of the two independent restrictions includes the power-of-two
condition, so the conversion needs no promise about the repetition base. -/
theorem valid_positive (h : I.valid rot) :
    ∀ j (u : Block I.D (m*I.g) I.g I.q I.R) b i,
      0 < dur I.instanceData j u b i := by
  intro j u b i
  obtain ⟨z, hz⟩ := h.1 j u b i
  rw [hz]
  exact Nat.pow_pos (by decide)

theorem feasible_iff (h : I.valid rot) (C : ℝ) :
    I.feasible C ↔ ShopModel.Achievable (routed I.instanceData I.R).time
      (routed I.instanceData I.R).before (routed I.instanceData I.R).conflict C := by
  constructor
  · rintro ⟨hc,s,hs⟩
    exact ⟨flatten s,(schedule_iff_positive I.instanceData s C
      (valid_positive I h)).mp ⟨hc,hs⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨hc,hs⟩ := (schedule_iff_positive I.instanceData
      (fun j u b i => t (j,u,b,i)) C (valid_positive I h)).mpr ht
    exact ⟨hc,_,hs⟩

/-- Natural and real start times attain the same integral deadlines. -/
theorem attained_iff_feasible (C : ℕ) : I.attained C ↔ I.feasible (C : ℝ) := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨Nat.cast_nonneg _, _, cast_schedule I.instanceData hs⟩
  · rintro ⟨_,s,hs⟩
    refine ⟨fun j u b i => ⌊s j u b i⌋₊, ?_⟩
    simpa only [Nat.floor_natCast] using integral I.instanceData hs

theorem attained_iff (h : I.valid rot) (C : ℕ) :
    I.attained C ↔ ShopModel.Achievable (routed I.instanceData I.R).time
      (routed I.instanceData I.R).before (routed I.instanceData I.R).conflict (C : ℝ) :=
  (attained_iff_feasible I C).trans (feasible_iff I h C)

theorem integral_optimum (h : I.valid rot) :
    ∃ T : ℕ, I.attained T ∧ ∀ C : ℝ, I.feasible C → (T : ℝ) ≤ C := by
  obtain ⟨T,t,ht,hmin,_⟩ := (routed I.instanceData I.R).optimum
  exact ⟨T,(attained_iff I h T).mpr ⟨_,ht⟩,
    fun C hc => hmin C ((feasible_iff I h C).mp hc)⟩

/-- Testing the approximation guarantee against integer schedules is
equivalent to testing it against all real schedules. -/
theorem approx_iff_real {ε : ℝ} (hε : 0 ≤ (m : ℝ) - ε) (alg : JS.Instance m → ℝ) :
    JS.Approx m rot ε alg ↔
      ∀ I : JS.Instance m, I.valid rot → I.feasible (alg I) ∧
        ∀ C : ℝ, I.feasible C → alg I ≤ (m - ε) * C := by
  constructor
  · intro ha I hi
    obtain ⟨hf,hr⟩ := ha I hi
    obtain ⟨T,ht,hmin⟩ := integral_optimum I hi
    exact ⟨hf,fun C hc => (hr T ht).trans (mul_le_mul_of_nonneg_left (hmin C hc) hε)⟩
  · intro ha I hi
    obtain ⟨hf,hr⟩ := ha I hi
    exact ⟨hf,fun C hc => hr _ ((attained_iff_feasible I C).mp hc)⟩

end PaperLink.JobShop
