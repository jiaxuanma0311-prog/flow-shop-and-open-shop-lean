import BinaryTree

/-! A.1: finite table rows versus independent symbols, with the common
seed already fixed. The one-sided success test suffices for domination.
The layer number counts down, so the first symbol is indexed by W-1. -/
namespace FlowShop.CurrentPaths.Seed
open Finset
noncomputable section
variable {A R C T Q : Type}

def mean [Fintype A] (f : A → ℝ) := (∑ i, f i) / Fintype.card A

theorem mean_mono [Fintype A] {f g : A → ℝ} (a : ∀ i, f i ≤ g i) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => a i) (Nat.cast_nonneg _)

theorem mean_const [Fintype A] [Nonempty A] (x : ℝ) : mean (fun _ : A => x) = x := by
  have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  simp [mean,mul_div_cancel_left₀ _ pos.ne']

theorem mean_add [Fintype A] (f g : A → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, sum_add_distrib,add_div]

structure Program (A Q : Type) where
  step : ℕ → Q → A → Q
  accept : Q → Bool

def onRow (p : Program A Q) (row : ℕ → A) : ℕ → Q → ℝ
  | 0, x => if p.accept x then 1 else 0
  | n+1, x => onRow p row n (p.step n x (row n))

def fresh [Fintype A] (p : Program A Q) : ℕ → Q → ℝ
  | 0, x => if p.accept x then 1 else 0
  | n+1, x => mean fun a => fresh p n (p.step n x a)

/-- Only the upper half of the advice guarantee is used. -/
def good [Fintype A] [Fintype R] (table : R → ℕ → A) (W width : ℕ) (δ : ℝ) :=
  ∀ (Q : Type) [Fintype Q], Fintype.card Q ≤ width → ∀ (p : Program A Q) x,
    mean (fun i => onRow p (table i) W x) ≤ fresh p W x + δ

structure Scan (A C T : Type) [LinearOrder T] where
  control : ℕ → C → A → C
  clock : ℕ → C → A → T → T
  mono : ∀ n c a, Monotone (clock n c a)
  deadline : T

variable [LinearOrder T]

def exactProgram (s : Scan A C T) : Program A (C × T) where
  step n x a := (s.control n x.1 a, s.clock n x.1 a x.2)
  accept x := decide (x.2 < s.deadline)

variable [Fintype A] [Nonempty A]

theorem fresh_bounds (p : Program A Q) (n : ℕ) (x : Q) :
    0 ≤ fresh p n x ∧ fresh p n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [fresh]; split <;> norm_num
  | succ n ih =>
    rw [fresh]
    constructor
    · exact (mean_const (A:=A) 0).symm.le.trans (mean_mono fun a => (ih _).1)
    · exact (mean_mono fun a => (ih _).2).trans_eq (mean_const _)

def bin (K : ℕ) (x : ℝ) : Fin (K+1) := ⟨min ⌊x*K⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem bin_val {x : ℝ} (b : x ≤ 1) (K : ℕ) : (bin K x).val = ⌊x*K⌋₊ := by
  have z := Nat.floor_mono (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg K))
  rw [one_mul,Nat.floor_natCast] at z
  exact min_eq_left z

theorem same_bin {K : ℕ} (kp : 0 < K) {x y : ℝ} (xb : x ≤ 1) (yb : y ≤ 1)
    (yn : 0 ≤ y) (same : bin K x = bin K y) :
    x < y + 1/(K:ℝ) := by
  have p : 0 < (K:ℝ) := by exact_mod_cast kp
  have z := congrArg Fin.val same
  rw [bin_val xb,bin_val yb] at z
  have zz := Nat.lt_floor_add_one (x*K)
  rw [z] at zz
  apply lt_of_mul_lt_mul_right _ p.le
  rw [add_mul,div_mul_cancel₀ _ p.ne']
  exact zz.trans_le (add_le_add_right (Nat.floor_le (mul_nonneg yn p.le)) _)

variable [Fintype T] [Inhabited T]

def code (s : Scan A C T) (K n : ℕ) (c : C) (x : T) :=
  bin K (fresh (exactProgram s) n (c,x))

def decode (s : Scan A C T) (K n : ℕ) (c : C) (q : Fin (K+1)) : T :=
  let cells := univ.filter (fun x => code s K n c x = q)
  if h : cells.Nonempty then cells.min' h else default

omit [Nonempty A] in
theorem roundtrip (s : Scan A C T) (K n : ℕ) (c : C) (x : T) :
    let y := decode s K n c (code s K n c x)
    y ≤ x ∧ code s K n c y = code s K n c x := by
  let cells := univ.filter (fun t => code s K n c t = code s K n c x)
  have mem : x ∈ cells := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have h : cells.Nonempty := ⟨x,mem⟩
  dsimp only [decode]
  rw [dif_pos h]
  exact ⟨min'_le cells x mem,(mem_filter.mp (min'_mem cells h)).2⟩

def compressed (s : Scan A C T) (K : ℕ) : Program A (C × Fin (K+1)) where
  step n x a :=
    let c := s.control n x.1 a
    let t := s.clock n x.1 a (decode s K (n+1) x.1 x.2)
    (c,code s K n c t)
  accept x := decide (decode s K 0 x.1 x.2 < s.deadline)

omit [Nonempty A] in
theorem upper_row (s : Scan A C T) (K : ℕ) (row : ℕ → A) (n : ℕ) (c : C)
    {x y : T} (earlier : y ≤ x) :
    onRow (exactProgram s) row n (c,x) ≤
      onRow (compressed s K) row n (c,code s K n c y) := by
  induction n generalizing x y c with
  | zero =>
    simp only [onRow,exactProgram,compressed,decide_eq_true_eq]
    split
    · next h =>
      rw [if_pos (lt_of_le_of_lt ((roundtrip s K 0 c y).1.trans earlier) h)]
    · split <;> norm_num
  | succ n ih =>
    simp only [onRow,exactProgram,compressed]
    exact ih _ (s.mono n c (row n) ((roundtrip s K (n+1) c y).1.trans earlier))

theorem compressed_fresh (s : Scan A C T) {K : ℕ} (kp : 0 < K)
    (n : ℕ) (c : C) (x : T) :
    fresh (compressed s K) n (c,code s K n c x) ≤
      fresh (exactProgram s) n (c,x) + (n:ℝ) * (1/(K:ℝ)) := by
  induction n generalizing c x with
  | zero =>
    let y := decode s K 0 c (code s K 0 c x)
    have a := fresh_bounds (exactProgram s) 0 (c,y)
    have b := fresh_bounds (exactProgram s) 0 (c,x)
    have h := same_bin kp a.2 b.2 b.1 (roundtrip s K 0 c x).2
    have z : 1 / (K:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast Nat.succ_le_of_lt kp)
    change fresh (exactProgram s) 0 (c,y) ≤ _
    simp only [fresh,Nat.cast_zero,zero_mul,add_zero] at h ⊢
    split_ifs at h ⊢ <;> linarith
  | succ n ih =>
    let y := decode s K (n+1) c (code s K (n+1) c x)
    have a := fresh_bounds (exactProgram s) (n+1) (c,y)
    have b := fresh_bounds (exactProgram s) (n+1) (c,x)
    have h := same_bin kp a.2 b.2 b.1 (roundtrip s K (n+1) c x).2
    have z := mean_mono (fun a => ih (s.control n c a) (s.clock n c a y))
    rw [mean_add,mean_const] at z
    rw [fresh] at h
    rw [fresh,Nat.cast_succ]
    change mean (fun a => fresh (compressed s K) n
      (s.control n c a,code s K n (s.control n c a) (s.clock n c a y))) ≤ _
    change mean (fun a => fresh (exactProgram s) n (s.control n c a,s.clock n c a y)) <
      fresh (exactProgram s) (n+1) (c,x) + 1/(K:ℝ) at h
    linarith

variable [Fintype C] [Fintype R]

theorem advice_bound (s : Scan A C T) (table : R → ℕ → A) {K W width : ℕ}
    (kp : 0 < K) (size : Fintype.card C * (K+1) ≤ width) {δ : ℝ}
    (advice : good table W width δ) (c : C) (x : T) :
    mean (fun i => onRow (exactProgram s) (table i) W (c,x)) ≤
      fresh (exactProgram s) W (c,x) + (W:ℝ)*(1/(K:ℝ)) + δ := by
  have card : Fintype.card (C × Fin (K+1)) ≤ width := by simpa using size
  exact (mean_mono (fun i => upper_row s K (table i) W c (le_refl x))).trans
    ((advice _ card (compressed s K) (c,code s K W c x)).trans
      (add_le_add (compressed_fresh s kp W c x) le_rfl))

theorem mean_add_const (f : A → ℝ) (c : ℝ) :
    mean (fun i => f i+c) = mean f+c := by rw [mean_add,mean_const]

theorem mean_commute {U V : Type} [Fintype U] [Fintype V] (f : U → V → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  ring

theorem mean_product {U V : Type} [Fintype U] [Fintype V] (f : U × V → ℝ) :
    mean f = mean (fun i => mean (fun j => f (i,j))) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,← sum_mul]
  rw [mul_inv_rev,← mul_assoc]

end
end FlowShop.CurrentPaths.Seed