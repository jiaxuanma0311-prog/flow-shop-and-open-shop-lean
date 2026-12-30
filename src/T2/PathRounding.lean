import T2.PathParameters

namespace FinalT2.Path.Rounding
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence Finset Real
noncomputable section
variable {ε γ x y : ℝ}

def idx (ε γ x : ℝ) := ⌊(log (x+ε)-log ε) / log (1+γ)⌋₊
def B (ε γ : ℝ) := idx ε γ 1

theorem idx_mono (he : 0 < ε) (hg : 0 < γ) (hx : 0 ≤ x) (xy : x ≤ y) :
    idx ε γ x ≤ idx ε γ y := by
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (sub_le_sub_right (log_le_log (show 0 < x+ε by positivity) (add_le_add_right xy ε)) _)
    (log_nonneg (by linarith)))

theorem factor (he : 0 < ε) (hg : 0 < γ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : idx ε γ x = idx ε γ y) :
    x+ε ≤ (1+γ)*(y+ε) := by
  have pos : 0 < log (1+γ) := log_pos (by linarith)
  have k := Nat.lt_floor_add_one ((log (x+ε)-log ε)/log (1+γ))
  unfold idx at h
  rw [h] at k
  have u := k.trans_le (add_le_add_right
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr
      (log_le_log he (show ε ≤ y+ε by linarith))) pos.le)) 1)
  have d := (div_lt_iff₀ pos).mp u
  rw [add_mul, div_mul_cancel₀ _ pos.ne'] at d
  rw [←log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  linarith

def bin (ε γ x : ℝ) : Fin (B ε γ+B ε γ+1) :=
  ⟨min (idx ε γ x + B ε γ - idx ε γ (1-x)) (B ε γ+B ε γ),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem bin_val (he : 0 < ε) (hg : 0 < γ) (hx : 0 ≤ x) (xu : x ≤ 1) :
    (bin ε γ x).val + idx ε γ (1-x) = idx ε γ x + B ε γ := by
  have a : idx ε γ x ≤ B ε γ := idx_mono he hg hx xu
  have b : idx ε γ (1-x) ≤ B ε γ := idx_mono he hg (by linarith) (by linarith)
  unfold bin
  simp only
  omega

theorem same (he : 0 < ε) (hg : 0 < γ) (hx : 0 ≤ x) (xu : x ≤ 1)
    (hy : 0 ≤ y) (yu : y ≤ 1) (h : bin ε γ x = bin ε γ y) :
    x+ε ≤ (1+γ)*(y+ε) ∧ 1-y+ε ≤ (1+γ)*(1-x+ε) := by
  have a := bin_val he hg hx xu
  have b := bin_val he hg hy yu
  rw [h] at a
  have eq : idx ε γ x = idx ε γ y ∧ idx ε γ (1-y) = idx ε γ (1-x) := by
    rcases le_total x y with le|le
    · have u := idx_mono he hg hx le
      have v := idx_mono he hg (show 0 ≤ 1-y by linarith) (show 1-y ≤ 1-x by linarith)
      omega
    · have u := idx_mono he hg hy le
      have v := idx_mono he hg (show 0 ≤ 1-x by linarith) (show 1-x ≤ 1-y by linarith)
      omega
  exact ⟨factor he hg hx hy eq.1,factor he hg (by linarith) (by linarith) eq.2⟩

variable {A C T : Type} [LinearOrder T] [Fintype T] [Inhabited T] [Fintype A] [Nonempty A]

def code (s : Scan A C T) (ε γ : ℝ) (n : ℕ) (c : C) (x : T) :=
  bin ε γ (fresh (exactProgram s) n (c,x))

def decode (s : Scan A C T) (ε γ : ℝ) (n : ℕ) (c : C)
    (q : Fin (B ε γ+B ε γ+1)) : T :=
  let cells := univ.filter (fun x => code s ε γ n c x = q)
  if h : cells.Nonempty then cells.min' h else default

omit [Nonempty A] in
theorem decode_ok (s : Scan A C T) (ε γ : ℝ) (n : ℕ) (c : C) (x : T) :
    let y := decode s ε γ n c (code s ε γ n c x)
    y ≤ x ∧ code s ε γ n c y = code s ε γ n c x := by
  let cells := univ.filter (fun t => code s ε γ n c t = code s ε γ n c x)
  have mem : x ∈ cells := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have h : cells.Nonempty := ⟨x,mem⟩
  dsimp only [decode]
  rw [dif_pos h]
  exact ⟨min'_le cells x mem,(mem_filter.mp (min'_mem cells h)).2⟩

def rounded (s : Scan A C T) (ε γ : ℝ) : Program A (C × Fin (B ε γ+B ε γ+1)) where
  step n x a :=
    let c := s.control n x.1 a
    let t := s.clock n x.1 a (decode s ε γ (n+1) x.1 x.2)
    (c,code s ε γ n c t)
  accept x := decide (decode s ε γ 0 x.1 x.2 < s.deadline)

omit [Nonempty A] in
theorem row_mono (s : Scan A C T) (ε γ : ℝ) (row : ℕ → A) (n : ℕ) (c : C)
    {x y : T} (earlier : y ≤ x) :
    onRow (exactProgram s) row n (c,x) ≤
      onRow (rounded s ε γ) row n (c,code s ε γ n c y) := by
  induction n generalizing x y c with
  | zero =>
    simp only [onRow,exactProgram,rounded,decide_eq_true_eq]
    split
    · next h => rw [if_pos (lt_of_le_of_lt ((decode_ok s ε γ 0 c y).1.trans earlier) h)]
    · split <;> norm_num
  | succ n ih =>
    simp only [onRow,exactProgram,rounded]
    exact ih _ (s.mono n c (row n) ((decode_ok s ε γ (n+1) c y).1.trans earlier))

theorem round_bound (s : Scan A C T) (he : 0 < ε) (hg : 0 < γ)
    (n : ℕ) (c : C) (x : T) :
    let x' := fresh (rounded s ε γ) n (c,code s ε γ n c x)
    let p := fresh (exactProgram s) n (c,x)
    x'+ε ≤ (1+γ)^(n+1)*(p+ε) ∧ 1-p+ε ≤ (1+γ)^(n+1)*(1-x'+ε) := by
  induction n generalizing c x with
  | zero =>
    let y := decode s ε γ 0 c (code s ε γ 0 c x)
    have a := fresh_bounds (exactProgram s) 0 (c,y)
    have b := fresh_bounds (exactProgram s) 0 (c,x)
    have t := same he hg a.1 a.2 b.1 b.2 (decode_ok s ε γ 0 c x).2
    rw [pow_one]
    exact t
  | succ n ih =>
    let y := decode s ε γ (n+1) c (code s ε γ (n+1) c x)
    let left := fun a => fresh (rounded s ε γ) n
      (s.control n c a,code s ε γ n (s.control n c a) (s.clock n c a y))
    let right := fun a => fresh (exactProgram s) n (s.control n c a,s.clock n c a y)
    let p := fresh (exactProgram s) (n+1) (c,x)
    have a := fresh_bounds (exactProgram s) (n+1) (c,y)
    have b := fresh_bounds (exactProgram s) (n+1) (c,x)
    have z := same he hg a.1 a.2 b.1 b.2 (decode_ok s ε γ (n+1) c x).2
    change mean right+ε ≤ (1+γ)*(p+ε) ∧ 1-p+ε ≤ (1+γ)*(1-mean right+ε) at z
    change mean left+ε ≤ _*(p+ε) ∧ 1-p+ε ≤ _*(1-mean left+ε)
    have l : mean (fun a => left a+ε) ≤ mean (fun a => (1+γ)^(n+1)*(right a+ε)) :=
      mean_mono fun a => (ih (s.control n c a) (s.clock n c a y)).1
    have r : mean (fun a => 1-right a+ε) ≤ mean (fun a => (1+γ)^(n+1)*(1-left a+ε)) :=
      mean_mono fun a => (ih (s.control n c a) (s.clock n c a y)).2
    have sub (f : A → ℝ) : mean (fun a => 1-f a+ε) = 1-mean f+ε := by
      rw [mean_add_const,show (fun a => 1-f a) = fun a => (1:ℝ)+(-1)*f a by funext a;ring,
        mean_add,mean_const,mean_scale]
      ring
    rw [mean_scale,mean_add_const,mean_add_const] at l
    rw [mean_scale,sub,sub] at r
    constructor
    · rw [pow_succ _ (n+1),mul_assoc]
      exact l.trans (mul_le_mul_of_nonneg_left z.1 (by positivity))
    · rw [pow_succ' _ (n+1),mul_assoc]
      exact z.2.trans (mul_le_mul_of_nonneg_left r (by positivity))

#print axioms round_bound
end
end FinalT2.Path.Rounding

