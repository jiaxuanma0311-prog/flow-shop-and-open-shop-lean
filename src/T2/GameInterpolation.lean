import T2.GamePaper

namespace FinalT2.GamePaper.InterpolationCheck
open FlowShop.Game.Projection
open Polynomial
set_option maxHeartbeats 500000

variable {q d : ℕ}

def unpack (q k : ℕ) (a : ℕ → ℕ) : ℕ :=
  match k with
  | 0 => 0
  | k+1 => a 0 + q * unpack q k (fun i => a (i+1))

theorem unpack_lt (k : ℕ) (a : ℕ → ℕ) (h : ∀ i < k, a i < q) :
    unpack q k a < q^k := by
  induction k generalizing a with
  | zero => simp [unpack]
  | succ k ih =>
    have le := Nat.mul_le_mul_left q (ih (fun j => a (j+1)) (fun j hj =>
      h (j+1) (Nat.succ_lt_succ hj)))
    rw [unpack,pow_succ']
    rw [Nat.mul_succ] at le
    have low := h 0 (by omega)
    omega

theorem unpack_digit (hq : 0 < q) (k : ℕ) (a : ℕ → ℕ) (h : ∀ i < k, a i < q)
    (i : ℕ) (hi : i < k) : digit q (unpack q k a) i = a i := by
  induction k generalizing a i with
  | zero => omega
  | succ k ih =>
    have low := h 0 (by omega)
    cases i with
    | zero => rw [unpack,digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
    | succ i =>
      rw [unpack,digit,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt low,zero_add]
      exact ih (fun j => a (j+1)) (fun j hj => h (j+1) (Nat.succ_lt_succ hj)) i (by omega)

variable [Fact q.Prime]
abbrev Vec (q d : ℕ) := Fin (d+1) → ZMod q

def ordinal (a : Vec q d) :=
  unpack q (d+1) (fun i => if h : i < d+1 then (a ⟨i,h⟩).val else 0)

theorem ordinal_lt (a : Vec q d) : ordinal a < q^(d+1) := by
  apply unpack_lt
  intro i hi
  rw [dif_pos hi]
  exact ZMod.val_lt _

def word (q d n : ℕ) : Vec q d := fun j => (digit q n j.val : ℕ)

theorem ordinal_ok (a : Vec q d) : word q d (ordinal a) = a := by
  funext i
  have h (j : ℕ) (hj : j < d+1) :
      (if h : j < d+1 then (a ⟨j,h⟩).val else 0) < q := by
    rw [dif_pos hj]
    exact ZMod.val_lt _
  rw [word,ordinal,unpack_digit (Fact.out : q.Prime).pos _ _ h i.val i.isLt,
    dif_pos i.isLt,ZMod.natCast_zmod_val]

theorem word_ok {n : ℕ} (h : n < q^(d+1)) : ordinal (word q d n) = n := by
  have hp := (Fact.out : q.Prime).pos
  apply digit_unique hp (ordinal_lt _) h
  intro i hi
  have he := congrFun (ordinal_ok (word q d n)) ⟨i,hi⟩
  have he' := congrArg ZMod.val he
  simp only [word,ZMod.val_natCast_of_lt (digit_lt hp _ _)] at he'
  exact he'

def atPoint (a : Vec q d) (x : ZMod q) : ZMod q :=
  ∑ i, a i * x^i.val

theorem atPoint_eq (a : Vec q d) (x : ZMod q) :
    atPoint a x = (Interpolation.poly a).eval x := by
  rw [Interpolation.poly,Polynomial.eval_finset_sum]
  simp [atPoint]

def values (a : Vec q d) : Vec q d := fun i => atPoint a i.val

theorem onto (dim : d < q) : Function.Surjective (values (q:=q) (d:=d)) := by
  have h : Function.Injective (fun i : Fin (d+1) => (i.val : ZMod q)) := by
    intro i j e
    have v := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt dim),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt dim)] at v
    exact Fin.ext v
  intro v
  obtain ⟨a,ha⟩ := Interpolation.onto _ h v
  exact ⟨a,by funext i; rw [values,atPoint_eq]; exact congrFun ha i⟩

/-- Search is used only in the construction of the fixed inverse matrix.
    The second component charges one per tested coefficient vector. -/
def scan (v : Vec q d) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    if values (word q d n) = v then (n,1)
    else let r := scan v n
         (r.1,r.2+1)

theorem scan_ok (v : Vec q d) (m : ℕ) : (scan v m).2 ≤ m ∧
    (∀ n, n < m → values (word q d n) = v → values (word q d (scan v m).1) = v) := by
  induction m with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan]
    split
    · next h => exact ⟨by simp,fun _ _ _ => h⟩
    · next h =>
      refine ⟨Nat.succ_le_succ ih.1,fun n lt hn => ih.2 n ?_ hn⟩
      have ne : n ≠ m := by rintro rfl; exact h hn
      omega

def unit (q : ℕ) (j : Fin (d+1)) : Vec q d := fun i => if i=j then 1 else 0

def column (q : ℕ) [Fact q.Prime] (j : Fin (d+1)) : Vec q d :=
  word q d (scan (unit q j) (q^(d+1))).1

theorem column_ok (dim : d < q) (j : Fin (d+1)) : values (column q j) = unit q j := by
  obtain ⟨a,h⟩ := onto dim (unit q j)
  exact (scan_ok (unit q j) _).2 (ordinal a) (ordinal_lt a) (by rw [ordinal_ok,h])

theorem setup_cost (q d : ℕ) [Fact q.Prime] :
    (∑ j : Fin (d+1), (scan (unit q j) (q^(d+1))).2) ≤ (d+1) * q^(d+1) := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin (d+1)))) =>
    (scan_ok (unit q j) (q^(d+1))).1)


def inverse (v : Vec q d) : Vec q d := fun i => ∑ j, v j * column q j i

theorem inverse_ok (dim : d < q) (v : Vec q d) : values (inverse v) = v := by
  funext k
  change (∑ i : Fin (d+1), (∑ j, v j * column q j i) * (k.val : ZMod q)^i.val) = _
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  have h (j : Fin (d+1)) : (∑ i : Fin (d+1), column q j i * (k.val : ZMod q)^i.val) =
      unit q j k := congrFun (column_ok dim j) k
  simp only [←Finset.mul_sum,h]
  simp [unit]

def decode (d n : ℕ) (w : ZMod q → ZMod q) : Option (Fin n) :=
  let a := inverse (q:=q) (d:=d) (fun i => w i.val)
  if h : ordinal a < n then
    if ∀ x, atPoint a x = w x then some ⟨ordinal a,h⟩ else none
  else none

theorem decode_iff (dim : d < q) {n : ℕ} (fit : n ≤ q^(d+1))
    (w : ZMod q → ZMod q) (i : Fin n) :
    decode d n w = some i ↔ ∀ x, atPoint (word q d i.val) x = w x := by
  let v : Vec q d := fun j => w j.val
  let a := inverse v
  constructor
  · intro h
    unfold decode at h
    dsimp only at h
    split at h
    · split at h
      · next eq =>
        have same : ordinal a = i.val := congrArg Fin.val (Option.some.inj h)
        rw [←same,ordinal_ok]
        exact eq
      · contradiction
    · contradiction
  · intro h
    have e : a = word q d i.val := by
      apply (Finite.injective_iff_surjective.mpr (onto dim))
      rw [show values a = v from inverse_ok dim v]
      exact funext (fun j => (h j.val).symm)
    have he : ordinal a = i.val := by rw [e,word_ok (i.isLt.trans_le fit)]
    have good : ∀ x, atPoint a x = w x := by rw [e]; exact h
    unfold decode
    dsimp only
    rw [dif_pos (show ordinal a < n from he.symm ▸ i.isLt),if_pos good]
    exact congrArg some (Fin.ext he)

theorem recode_iff {A : Type} [Fintype A] (num : A ≃ Fin (Fintype.card A))
    (dim : d < q) (fit : Fintype.card A ≤ q^(d+1)) (w : ZMod q → ZMod q) (s : A) :
    decode d (Fintype.card A) w = some (num s) ↔ ∀ x, (code num q d s).eval x = w x := by
  rw [decode_iff dim fit]
  simp only [atPoint_eq]
  rfl

#print axioms recode_iff
#print axioms setup_cost
end FinalT2.GamePaper.InterpolationCheck
