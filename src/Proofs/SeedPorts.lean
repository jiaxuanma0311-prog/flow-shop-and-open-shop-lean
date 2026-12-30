import SeedAdvice

/-! Averaging shared starts and fresh ports. We condition only on a
single scan symbol at a time, so the control may change adaptively. -/
namespace FlowShop.CurrentPaths.Seed
open Finset FlowShop.CallFlows
noncomputable section
variable {A C U V R : Type} {N : ℕ}

def dist [Fintype A] (x : A → Fin N) (i : ℕ) :=
  mean fun a => if (x a).val = i then 1 else 0

theorem dist_cdf [Fintype A] (x : A → Fin N) (k : ℕ) :
    ∑ i ∈ range k, dist x i = mean (fun a => if (x a).val < k then 1 else 0) := by
  simp only [dist,mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  simp [sum_ite_eq,mem_range]

theorem dist_expect [Fintype A] (x : A → Fin N) (f : ℕ → ℝ) :
    ∑ i ∈ range N, dist x i * f i = mean (fun a => f (x a).val) := by
  unfold dist mean
  simp only [div_eq_mul_inv,mul_right_comm _ (Fintype.card A : ℝ)⁻¹,← sum_mul]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul,sum_ite_eq,mem_range]

def prefixError [Fintype A] [Fintype U] (port : U → A → U)
    (x : U → Fin N) (u : U) (k : ℕ) :=
  mean (fun a => if (x (port u a)).val < k then 1 else 0) -
  mean (fun z => if (x z).val < k then 1 else 0)

def prefixBound [Fintype A] [Fintype U] (port : U → A → U) (N : ℕ) (δ : ℝ) :=
  ∀ x : U → Fin N, ∃ e : U → ℝ, (∀ u, 0 ≤ e u) ∧ mean e ≤ δ ∧
    ∀ u k, prefixError port x u k ≤ e u

theorem prefix_test [Fintype A] [Fintype U] (port : U → A → U)
    (x : U → Fin N) (u : U) (f : Fin N → ℝ)
    (anti : Antitone f) (nn : ∀ i, 0 ≤ f i) (small : ∀ i, f i ≤ 1)
    {e : ℝ} (en : 0 ≤ e) (bound : ∀ k, prefixError port x u k ≤ e) :
    mean (fun a => f (x (port u a))) ≤ mean (fun z => f (x z)) + e := by
  let g := fun i : ℕ => if h : i < N then f ⟨i,h⟩ else 0
  have gn (i) : 0 ≤ g i := by unfold g; split; exact nn _; exact le_rfl
  have gi (i) : g i ≤ 1 := by unfold g; split; exact small _; exact zero_le_one
  have ga : Antitone g := by
    intro i j ij
    by_cases b : j < N
    · have a : i < N := lt_of_le_of_lt ij b
      unfold g; rw [dif_pos a,dif_pos b]
      exact anti ij
    simpa only [show g j = 0 by simp [g,b]] using gn i
  let y := fun a => x (port u a)
  let d := fun i => dist x i + (if i = 0 then e else 0)
  have cmp (k : ℕ) : ∑ i ∈ range k, dist y i ≤ ∑ i ∈ range k, d i := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [d,sum_add_distrib,dist_cdf,sum_ite_eq',mem_range,Nat.succ_pos,if_true]
      exact sub_le_iff_le_add'.mp (bound _)
  have t := cdf_test (dist y) d g N cmp gn ga
  have n := (x u).isLt
  have n' : 0 < N := Nat.zero_lt_of_lt n
  simp only [d,add_mul,sum_add_distrib,dist_expect,ite_mul,zero_mul,sum_ite_eq',mem_range,
    n',if_true] at t
  have eq (a : Fin N) : g a.val = f a := by simp [g]
  simp only [y,eq] at t
  exact t.trans (add_le_add le_rfl (mul_le_of_le_one_right en (gi 0)))

variable [Fintype A] [Fintype U] [Fintype V]

theorem suffix_bound (port : U → V → U) {δ : ℝ} (small : prefixBound port N δ)
    (x : U → Fin N) (f : U → Fin N → ℝ)
    (anti : ∀ u, Antitone (f u)) (nn : ∀ u i, 0 ≤ f u i) (hi : ∀ u i, f u i ≤ 1) :
    mean (fun u => mean (fun a => f u (x (port u a)))) ≤
      mean (fun z => mean (fun u => f u (x z))) + δ := by
  obtain ⟨e,en,eb,ee⟩ := small x
  have t := mean_mono (fun u => prefix_test port x u (f u) (anti u) (nn u) (hi u) (en u) (ee u))
  rw [mean_add,mean_commute (fun u z => f u (x z))] at t
  exact t.trans (add_le_add le_rfl eb)

theorem suffix_anti (s : Scan A C (Fin N)) (n : ℕ) (c : C) :
    Antitone (fun x => fresh (exactProgram s) n (c,x)) := by
  induction n generalizing c with
  | zero =>
    intro i j h
    simp only [fresh,exactProgram,decide_eq_true_eq]
    split
    · next l => rw [if_pos (lt_of_le_of_lt h l)]
    · split <;> norm_num
  | succ n ih =>
    intro i j h
    simp only [fresh]
    exact mean_mono fun a => ih _ (s.mono n c a h)

/-- A branch symbol controls the scan. Its ports only affect the clock.
Inactive symbols are obtained by using the identity clock. -/
structure Block (A C U : Type) (N : ℕ) where
  control : ℕ → C → A → C
  clock : ℕ → C → A → U → Fin N → Fin N
  mono : ∀ n c a u, Monotone (clock n c a u)
  deadline : Fin N

def instantiate (b : Block A C U N) (seed : V → U) : Scan (A × V) C (Fin N) where
  control n c a := b.control n c a.1
  clock n c a := b.clock n c a.1 (seed a.2)
  mono _ _ _ := b.mono _ _ _ _
  deadline := b.deadline

def value (b : Block A C U N) (seed : V → U) (n : ℕ) (c : C) (t : Fin N) :=
  fresh (exactProgram (instantiate b seed)) n (c,t)

omit [Fintype U] in
theorem value_step (b : Block A C U N) (seed : V → U) (n : ℕ) (c : C) (t : Fin N) :
    value b seed (n+1) c t =
      mean (fun a => mean (fun v => value b seed n (b.control n c a) (b.clock n c a (seed v) t))) := by
  unfold value
  rw [fresh,mean_product]
  rfl

variable [Nonempty A] [Nonempty V] [Nonempty U]

theorem shared_seed (b : Block A C U N) (port : U → V → U)
    {δ : ℝ} (small : prefixBound port N δ) (n : ℕ) (c : C) (t : Fin N) :
    mean (fun u => value b (port u) n c t) ≤ value b id n c t + (n:ℝ)*δ := by
  induction n generalizing c t with
  | zero =>
    simp [value,fresh,exactProgram,instantiate,mean_const]
  | succ n ih =>
    have per (a : A) :
        mean (fun u => mean (fun v =>
          value b (port u) n (b.control n c a) (b.clock n c a (port u v) t))) ≤
        mean (fun z => value b id n (b.control n c a) (b.clock n c a z t)) +
          ((n:ℝ)+1)*δ := by
      let x := fun z => b.clock n c a z t
      let f := fun u i => value b (port u) n (b.control n c a) i
      have h := suffix_bound port small x f (fun u => suffix_anti (instantiate b (port u)) n _)
        (fun u i => (fresh_bounds (exactProgram (instantiate b (port u))) n (_,i)).1)
        (fun u i => (fresh_bounds (exactProgram (instantiate b (port u))) n (_,i)).2)
      refine h.trans ?_
      have v := mean_mono (fun z => ih (b.control n c a) (x z))
      rw [mean_add_const] at v
      refine (add_le_add v le_rfl).trans_eq ?_
      rw [add_assoc,add_mul,one_mul]
    simp_rw [value_step]
    rw [mean_commute, Nat.cast_succ]
    have z := mean_mono per
    rw [mean_add_const] at z
    exact z

variable [Fintype R] [Fintype C]

def actual (b : Block A C U N) (port : U → V → U)
    (table : R → ℕ → A × V) (W : ℕ) (c : C) (t : Fin N) :=
  mean (fun u => mean (fun i => onRow (exactProgram (instantiate b (port u))) (table i) W (c,t)))

omit [Nonempty V] [Nonempty A] [Fintype C] [Fintype A] [Fintype V] in
theorem actual_upper [Nonempty R] (b : Block A C U N) (port : U → V → U)
    (table : R → ℕ → A × V) (W : ℕ) (c : C) (t : Fin N) :
    actual b port table W c t ≤ 1 := by
  have pt (p : Program (A × V) (C × Fin N)) (row : ℕ → A × V) (n : ℕ) (q : C × Fin N) :
      onRow p row n q ≤ 1 := by
    induction n generalizing q with
    | zero => rw [onRow]; split <;> norm_num
    | succ n ih => rw [onRow]; exact ih _
  unfold actual
  refine le_trans (mean_mono ?_) (mean_const (A:=U) 1).le
  intro u
  exact (mean_mono (fun i => pt _ (table i) W _)).trans_eq (mean_const 1)

theorem block_test [Inhabited (Fin N)] (b : Block A C U N) (port : U → V → U)
    (table : R → ℕ → A × V) {W width K : ℕ} {δ ε : ℝ}
    (small : prefixBound port N ε) (kp : 0 < K) (size : Fintype.card C * (K+1) ≤ width)
    (advice : good table W width δ) (c : C) (t : Fin N) :
    actual b port table W c t ≤
      value b id W c t + ((W:ℝ)*ε + W*(1/(K:ℝ)) + δ) := by
  have z := mean_mono (fun u => advice_bound (instantiate b (port u)) table kp size advice c t)
  rw [mean_add_const,mean_add_const] at z
  refine z.trans ?_
  have e := shared_seed b port small W c t
  unfold value at *
  linarith

open FlowShop.ResetKernel
/-- A concrete table and walks, followed by the exact randomized
correction. The two remaining equalities link the fresh-seed program
and the corrected children's joint law to the corresponding lists of calls. -/
theorem corrected_block [Nonempty R] {T : ℕ} (b : Block A C U (T+2)) (port : U → V → U)
    (table : R → ℕ → A × V) {W width K : ℕ} {δ ε η : ℝ}
    (small : prefixBound port (T+2) ε) (kp : 0 < K) (size : Fintype.card C * (K+1) ≤ width)
    (advice : good table W width δ) (c : C) (t : Fin (T+2))
    (allowance : (W:ℝ)*ε + W*(1/(K:ℝ)) + δ ≤ η) (lo : 0 ≤ η) (hi : η ≤ 1)
    (cutoff : t.val < b.deadline.val)
    {Ω X : Type} [Fintype X] (w : Ω → ℝ) (y : Ω → Fin (T+2))
    (nn : ∀ i, 0 ≤ w i) (one : HasSum w 1) (after : ∀ i, t ≤ y i)
    (p : X → ℝ) (hp : ∀ a, 0 ≤ p a) (visits : X → List Visit) (reward : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ reward i) (hdec : Antitone reward)
    (ref : cdf w y b.deadline.val =
      ∑ a, p a * through Visit.full (T+2) reward (visits a) t.val)
    (benchmark : value b id W c t =
      ∑ a, p a * through Visit.short (T+2) reward (visits a) t.val) :
    actual b port table W c t ≤ cdf (weight w y η) (output t y) b.deadline.val := by
  refine local_dominance w y nn one lo hi after cutoff p hp visits reward hr hdec ref
    (actual_upper b port table W c t) ?_
  rw [← benchmark]
  exact (block_test b port table small kp size advice c t).trans (add_le_add le_rfl allowance)

end
end FlowShop.CurrentPaths.Seed