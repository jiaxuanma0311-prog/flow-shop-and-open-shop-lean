import SeedPorts
/-! Recover the seed-dependent cutoff estimate from a fixed-event
average over starts. Tied exit times are never split. -/
namespace FlowShop.CurrentPaths.Seed
open Finset
noncomputable section
variable {U V I : Type} [Fintype U] [Fintype V] [Fintype I] {N : ℕ}

theorem mean_sum (f : U → I → ℝ) :
    mean (fun u => ∑ i, f u i) = ∑ i, mean (fun u => f u i) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

omit [Fintype V] in
theorem uniform_port (port : U → V → U)
    (permutation : ∀ v, Function.Bijective (fun u => port u v)) (v : V) (test : U → ℝ) :
    mean (fun u => test (port u v)) = mean test := by
  unfold mean
  exact congrArg (fun z : ℝ => z / Fintype.card U) (Equiv.sum_comp
    (Equiv.ofBijective (fun u => port u v) (permutation v)) test)

def mixes (port : U → V → U) (b : ℝ) :=
  ∀ f : U → Bool, mean (fun u =>
    |mean (fun v => if f (port u v) then 1 else 0) -
      mean (fun z => if f z then 1 else 0)|) ≤ b

def prob (x : U → Fin N) (k : ℕ) := mean fun z => if (x z).val < k then 1 else 0

def cutoff (x : U → Fin N) (K : ℕ) (i : Fin (K+1)) :=
  let grid := (range (N+1)).filter fun k => bin K (prob x k) = i
  if h : grid.Nonempty then grid.max' h else 0

theorem retain (x : U → Fin N) (K k : ℕ) (hk : k ≤ N) :
    let l := cutoff x K (bin K (prob x k))
    k ≤ l ∧ bin K (prob x l) = bin K (prob x k) := by
  let grid := (range (N+1)).filter fun j => bin K (prob x j) = bin K (prob x k)
  have mem : k ∈ grid := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  have h : grid.Nonempty := ⟨k,mem⟩
  dsimp only [cutoff]
  rw [dif_pos h]
  exact ⟨le_max' grid k mem,(mem_filter.mp (max'_mem grid h)).2⟩

variable [Nonempty U]

theorem net (port : U → V → U) {b δ : ℝ} {K : ℕ} (kp : 0 < K)
    (mix : mixes port b) (size : ((K:ℝ)+1)*b + 1/K ≤ δ) :
    prefixBound port N δ := by
  intro x
  let err := fun u i => |prefixError port x u (cutoff x K i)|
  have nn (u : U) (i) : 0 ≤ err u i := abs_nonneg _
  have bound (i : Fin (K+1)) : mean (fun u => err u i) ≤ b := by
    simpa only [err,prefixError,decide_eq_true_eq] using
      mix (fun z => decide ((x z).val < cutoff x K i))
  refine ⟨fun u => (∑ i, err u i) + 1/K, fun u => add_nonneg
    (sum_nonneg (fun i _ => nn u i)) (by positivity),?_,?_⟩
  · rw [mean_add_const,mean_sum]
    have h := sum_le_sum (s:=univ) fun i _ => bound i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h
    exact (add_le_add h le_rfl).trans size
  intro u k
  have cut : prefixError port x u k = prefixError port x u (min k N) := by
    have eq (z : U) : ((x z).val < min k N) = ((x z).val < k) := by
      simp [(x z).isLt]
    simp only [prefixError,eq]
  rw [cut]
  let j := min k N
  let i := bin K (prob x j)
  let l := cutoff x K i
  have r := retain x K j (min_le_right k N)
  have p (s) : 0 ≤ prob x s ∧ prob x s ≤ 1 := by
    constructor
    · refine le_trans (mean_const (A:=U) 0).symm.le (mean_mono ?_)
      intro z; split <;> norm_num
    · refine le_trans (mean_mono ?_) (mean_const (A:=U) 1).le
      intro z; split <;> norm_num
  have dist : prob x l < prob x j + 1/(K:ℝ) := same_bin kp (p l).2 (p j).2 (p j).1 r.2
  have cmp : prob (fun v => x (port u v)) j ≤ prob (fun v => x (port u v)) l := by
    apply mean_mono
    intro v
    split
    · next h => rw [if_pos (lt_of_lt_of_le h r.1)]
    · split <;> norm_num
  have one : prefixError port x u l ≤ ∑ i, err u i :=
    (le_abs_self _).trans (single_le_sum (f:=err u) (fun i _ => nn u i) (mem_univ i))
  change prob (fun v => x (port u v)) l - prob x l ≤ _ at one
  change prob (fun v => x (port u v)) j - prob x j ≤ _
  linarith

end
end FlowShop.CurrentPaths.Seed