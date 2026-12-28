import JointRecords
import SeedNet
namespace FlowShop.CurrentPaths.Joint
open Finset
noncomputable section
variable {T : ℕ} {X : Type}
namespace Kernel
abbrev K (T : ℕ) := Clock T → Law (Clock T)
def bit (n : ℕ) (x : Clock T) : ℝ := if x.val < n then 1 else 0
def mass (p : Law (Clock T)) (i : ℕ) := p.E (fun x => if x.val = i then 1 else 0)
theorem cdf (p : Law (Clock T)) (n : ℕ) :
    ∑ i ∈ range n, mass p i = p.E (bit n) := by
  simp only [mass,Law.interchange]
  simp [bit,sum_ite_eq,mem_range]
  rfl

theorem eval (p : Law (Clock T)) (f : ℕ → ℝ) :
    ∑ i ∈ range (T+2), mass p i * f i = p.E (fun x => f x.val) := by
  simp only [mass,Law.E,sum_mul,mul_assoc]
  rw [sum_comm]
  simp [ite_mul,mem_range,sum_ite_eq]

def Dominates (p q : K T) := ∀ t n, (q t).E (bit n) ≤ (p t).E (bit n)
def Ordered (q : K T) := ∀ n, Antitone (fun t => (q t).E (bit n))
def Forward (q : K T) := ∀ t i, t ≤ (q t).read i

theorem indicator (p : Law (Clock T)) (n : ℕ) : 0 ≤ p.E (bit n) ∧ p.E (bit n) ≤ 1 := by
  constructor
  · rw [← p.constE 0]
    exact p.mono (by intro; simp only [bit]; split <;> norm_num)
  · rw [← p.constE 1]
    exact p.mono (by intro; simp only [bit]; split <;> norm_num)

theorem Dominates.test {p q : K T} (h : Dominates p q)
    (f : Clock T → ℝ) (nn : ∀ i, 0 ≤ f i) (anti : Antitone f) (t : Clock T) :
    (q t).E f ≤ (p t).E f := by
  let g := fun i : ℕ => if e : i < T+2 then f ⟨i,e⟩ else 0
  have gn (i) : 0 ≤ g i := by unfold g; split; exact nn _; exact le_rfl
  have ga : Antitone g := by
    intro i j ij
    by_cases b : j < T+2
    · have a : i < T+2 := lt_of_le_of_lt ij b
      unfold g; rw [dif_pos a,dif_pos b]
      exact anti ij
    · simpa [g,b] using gn i
  have u := FlowShop.CallFlows.cdf_test (mass (q t)) (mass (p t)) g (T+2)
    (fun i => by rw [cdf,cdf]; exact h t i) gn ga
  rw [eval,eval] at u
  simpa [g] using u

def split (c : Config) (p q : K T) : K T := fun t =>
  Law.fork c.β c.lo c.hi (p t) (q t) ((p t).bind q)

theorem combine (c : Config) {p q a b : K T}
    (left : Dominates p a) (right : Dominates q b) (ord : Ordered b) :
    Dominates (split c p q) (split c a b) := by
  intro t n
  have h : ((a t).bind b).E (bit n) ≤ ((p t).bind q).E (bit n) := by
    rw [Law.bindE,Law.bindE]
    exact (left.test _ (fun i => (indicator (b i) n).1) (ord n) t).trans
      ((p t).mono (fun _ => right _ _))
  simp only [split,Law.forkE]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (left t n) (by norm_num))
    (mul_le_mul_of_nonneg_left (right t n) (sub_nonneg.mpr c.hi))) (mul_le_mul_of_nonneg_left h c.lo)

def clock (p : Clock T → Law (Trace X T)) : K T := fun t => (p t).map Trace.out

theorem exit_cdf (p : Law (Trace X T)) (n : ℕ) :
    (p.map Trace.out).E (bit n) = FlowShop.ResetKernel.cdf p.w (fun i => (p.read i).out) n := by
  simp [Law.map,Law.E,bit,FlowShop.ResetKernel.cdf,tsum_fintype,mul_ite]
theorem branch_cdf (c : Config) (p q : Clock T → Law (Trace X T))
    (t : Clock T) (n : ℕ) :
    ((Trace.branch c t (p t) q).map Trace.out).E (bit n) =
    (split c (clock p) (clock q) t).E (bit n) := by
  simp only [Trace.branch,split,clock,Law.mapE,Law.forkE,Trace.seqE,Law.bindE]
  rfl

theorem reset_step {c : Config} (flag : Bool) (p : Clock T → Law (Trace X T))
    (valid : ∀ t i, t ≤ ((p t).read i).out) (g : K T) (adv : Forward g)
    (bound : ∀ t n, t.val < n →
      (g t).E (bit n) ≤ (clock p t).E (bit n) + if flag then c.η else 0) :
    Dominates (clock (fun t => Trace.correct c flag t (p t))) g := by
  intro t n
  by_cases h : t.val < n
  · have e := bound t n h
    cases flag
    · simpa [Trace.correct] using e
    · simp only [clock,Trace.correct,↓reduceIte,exit_cdf] at e ⊢
      rw [Law.trimCDF _ _ _ _ _ t (by intro; rfl) (valid t),if_pos h]
      exact le_min (indicator _ _).2 e
  · refine le_trans ?_ (indicator _ _).1
    rw [← (g t).constE 0]
    refine (g t).mono (fun i => ?_)
    exact le_of_eq (if_neg (not_lt.mpr (Nat.le_trans (not_lt.mp h) (adv t i))))
end Kernel
end
end FlowShop.CurrentPaths.Joint

